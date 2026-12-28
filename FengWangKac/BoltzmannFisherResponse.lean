import FengWangKac.BoltzmannFisherSpeedBound

/-! # An integrable response bound for the transported derivative of a cutoff operator -/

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

def responseCost (γ C L : ℝ) := (5+2*|γ|)*C^2*L

theorem responseCost_nonneg (hl : 0 ≤ L) (γ C : ℝ) : 0 ≤ responseCost γ C L := by
  unfold responseCost
  positivity

theorem response_bound (hf : LogSlice f c C a A L) (γ : ℝ) (x : Event) :
    ‖response γ f (before x) (after x)‖ ≤
      responseCost γ C L * (pairBell a x.1 * pairSize x.1) := by
  have hl := hf.logControl.nonneg
  have he : 0 ≤ pairBell a x.1 := (exp_pos _).le
  have ht := pairSize_pos x.1
  have hp := product_pos hf.density (before x)
  have hq := product_pos hf.density (after x)
  have h₁ := transported_bound hf.logControl (after x) (incoming x.1)
  rw [show pairSize (after x) = pairSize x.1 from pairSize_outgoing _ _] at h₁
  have h₂ : product f f (after x)/2 ≤ C^2 * pairBell a x.1 / 2 :=
    div_le_div_of_nonneg_right (hf.bounds.outgoing_upper x) zero_le_two
  have h₃ := mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity)
  have h₄ := mul_le_mul (hf.bounds.pair_upper x.1) (score_left hf.logControl x.1)
    (norm_nonneg _) (by positivity)
  rw [response]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (half_pos hq).le,
    Real.norm_of_nonneg hp.le,Real.norm_eq_abs]
  exact (add_le_add (add_le_add h₃ h₄) (speed_bound hf γ x)).trans_eq
    (by unfold responseCost; ring)

end Fisher

end FengWangKac.Boltzmann
