import FengWangKac.BoltzmannFisherRegular

/-! # The center contribution to Fisher dissipation for regular logarithmic slices -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace Center

def cost (f : Velocity → ℝ) (x : Event) :=
  (product f f (before x) + product f f (after x))/4 *
    ‖parallel f (before x) - parallel f (after x)‖^2

def diss (b : Angular) (γ : ℝ) (f : Velocity → ℝ) := ∫ x, cost f x ∂(full b γ).law

theorem measurable_cost (hf : LogSlice f c C a A L) : Measurable (cost f) := by
  have ha : Measurable after := continuous_outgoing.measurable
  have hd := hf.continuous.measurable
  have hs : Measurable (logGradient f) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.measurable.comp (measurable_fderiv _ _)
  have hr : Measurable (parallel f) := (hs.comp measurable_fst).add (hs.comp measurable_snd)
  have hm : Measurable (product f f) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  exact (((hm.comp measurable_fst).add (hm.comp ha)).div_const _).mul
    (((hr.comp measurable_fst).sub (hr.comp ha)).norm.pow_const (2:ℕ))

theorem increment (hf : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    ‖parallel f p - parallel f (outgoing p σ)‖ ≤ 2*L*pairSize p*‖shift p σ‖ := by
  have h₁ := score_increment hf.logControl (pairSize_one p) (shifted_left p σ) (pairSize_left p)
  have h₂ := score_increment hf.logControl (pairSize_one p) (shifted_right p σ) (pairSize_right p)
  rw [add_sub_cancel_left] at h₁
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at h₂
  rw [norm_sub_rev,outgoing_shift,parallel,parallel,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem cost_nonneg (hf : PositiveDensity f) (x : Event) :
    0 ≤ cost f x := mul_nonneg
  (div_nonneg (add_pos (product_pos hf _) (product_pos hf _)).le (by norm_num)) (sq_nonneg _)

theorem cost_bound (hf : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    cost f (p,σ) ≤ 2*C^2*L^2 * (pairBell a p * pairSize p ^ 3) *
      (1-cosine p σ) := by
  have he := pairSize_pos p
  have hi : 0 ≤ pairBell a p := (exp_pos _).le
  have h₁ : (product f f p + product f f (after (p,σ)))/4 ≤ C^2 * pairBell a p / 2 := by
    linarith only [hf.bounds.pair_upper p,show product f f (after (p,σ)) ≤ C^2 * pairBell a p
      from hf.bounds.outgoing_upper (p,σ)]
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (increment hf p σ) 2
  have h₃ : ‖shift p σ‖^2 ≤ pairSize p * (1-dot (incoming p) σ) := by
    rw [shift_square]
    exact mul_le_mul_of_nonneg_right (by unfold pairSize; linarith only [speed_sq p])
      (sub_nonneg.mpr (dot_le _ _))
  rw [mul_pow] at h₂
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))
  refine (mul_le_mul h₁ h₄ (sq_nonneg _) (by positivity)).trans_eq ?_
  change _ = _ * (1-dot (incoming p) σ)
  ring

theorem cost_integrable (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (cost f) (full b γ).law := by
  refine grazing_integrable (m₀ := 3) hb hf.bounds.decay hγ (measurable_cost hf)
    (by positivity : 0 ≤ 2*C^2*L^2) (fun x => ?_)
  rw [abs_of_nonneg (cost_nonneg hf.density _)]
  exact cost_bound hf _ _

theorem diss_nonneg (b : Angular) (γ : ℝ) (hf : PositiveDensity f) : 0 ≤ diss b γ f :=
  integral_nonneg (cost_nonneg hf)

end Center
end Fisher
end FengWangKac.Boltzmann
