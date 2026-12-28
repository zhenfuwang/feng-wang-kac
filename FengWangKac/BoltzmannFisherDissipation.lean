import FengWangKac.BoltzmannFisherRemainder
import FengWangKac.BoltzmannFisherRotation

/-! # Finiteness and signed comparison of both Fisher contributions for the full kernel -/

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

theorem dissipation_nonneg (hf : PositiveDensity f) (x : Event) :
    0 ≤ dissipation f x := mul_nonneg
  (div_nonneg (add_pos (product_pos hf _) (product_pos hf _)).le (by norm_num)) (sq_nonneg _)

theorem dissipation_bound (hf : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    dissipation f (p,σ) ≤ 8*C^2*L^2 * (pairBell a p * pairSize p ^ 3) *
      (1-cosine p σ) := by
  have he := pairSize_pos p
  have hi : 0 ≤ pairBell a p := (exp_pos _).le
  have h₁ : (product f f p + product f f (after (p,σ)))/4 ≤ C^2 * pairBell a p / 2 := by
    linarith only [hf.bounds.pair_upper p,show product f f (after (p,σ)) ≤ C^2 * pairBell a p
      from hf.bounds.outgoing_upper (p,σ)]
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (rotation_increment hf p σ) 2
  have h₃ : ‖shift p σ‖^2 ≤ pairSize p * (1-dot (incoming p) σ) := by
    rw [shift_square]
    exact mul_le_mul_of_nonneg_right (by unfold pairSize; linarith only [speed_sq p])
      (sub_nonneg.mpr (dot_le _ _))
  rw [mul_pow] at h₂
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))
  refine (mul_le_mul h₁ h₄ (sq_nonneg _) (by positivity)).trans_eq ?_
  change _ = _ * (1-dot (incoming p) σ)
  ring

theorem dissipation_integrable (hf : Datum f C a L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (dissipation f) (full b γ).law := by
  refine grazing_integrable (m₀ := 3) hb hf.decay hγ (measurable_dissipation hf)
    (by positivity : 0 ≤ 8*C^2*L^2) (fun x => ?_)
  rw [abs_of_nonneg (dissipation_nonneg hf.density _)]
  exact dissipation_bound hf.slice _ _

theorem SphereGap.balance (h : SphereGap (unfolded b) Λ) (hg : γ^2 ≤ 4*Λ)
    (hf : Datum f C a L) (hb : b.Folded) (hγ : VerySoft γ) :
    (∫ x, remainder γ f x - dissipation f x ∂(full b γ).law) ≤ 0 := by
  have hr := remainder_integrable hf hb hγ
  have hd := dissipation_integrable hf hb hγ
  have h₁ := ae_of_all (full b γ).law (remainder_nonneg hf.density γ)
  have h₂ := ae_of_all (full b γ).law (dissipation_nonneg hf.density)
  rw [integral_sub hr hd,sub_nonpos]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h₂)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hr h₁,ofReal_integral_eq_lintegral_ofReal hd h₂]
  exact h.integrated hg hf

end Fisher

end FengWangKac.Boltzmann
