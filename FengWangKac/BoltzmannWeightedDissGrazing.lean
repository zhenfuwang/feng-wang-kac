import FengWangKac.BoltzmannWeightedDissQuartet
import FengWangKac.BoltzmannCenterCost

/-! # Integrability of the retained terms for the full angular law -/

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
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
namespace Retained
open Weighted

theorem gain_bound (hf : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    gain j₀ f p (outgoing p σ) ≤
      3*L^2*pairSize p^(j₀+1+3)*(1-cosine p σ) := by
  have hi := score_increment hf.logControl (pairSize_one p) (shifted_left p σ) (pairSize_left p)
  rw [add_sub_cancel_left] at hi
  have hj : ‖increment f p (outgoing p σ)‖ ≤ L*pairSize p*‖shift p σ‖ := by
    rw [increment,norm_sub_rev,outgoing_shift]
    exact hi
  have hh := floor_le_power j₀ (outgoing p σ)
  rw [pairSize_outgoing] at hh
  have hs : surplus j₀ (outgoing p σ) ≤ pairSize p^(j₀+1) := by
    have h₁ := pow_le_pow_left₀ (linearEnergy_pos _).le (pairSize_left (outgoing p σ)) (j₀+1)
    rw [pairSize_outgoing] at h₁
    exact (sub_le_self _ (floor_nonneg j₀ _)).trans h₁
  have h₀ : ‖shift p σ‖^2 ≤ pairSize p * (1-dot (incoming p) σ) := by
    rw [shift_square]
    exact mul_le_mul_of_nonneg_right (by unfold pairSize; linarith only [speed_sq p])
      (sub_nonneg.mpr (dot_le _ _))
  have hp := pairSize_pos p
  have h₁ := mul_le_mul (div_le_div_of_nonneg_right hh zero_le_two)
    (pow_le_pow_left₀ (norm_nonneg _) (Center.increment hf p σ) 2) (sq_nonneg _) (by positivity)
  have h₂ := mul_le_mul (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 4))
    (pow_le_pow_left₀ (norm_nonneg _) hj 2) (sq_nonneg _) (by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  change _ ≤ _ * (1-dot (incoming p) σ)
  rw [pow_add _ (j₀+1) 3]
  linarith only [mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ L^2 * pairSize p^(j₀+1) * pairSize p^2 by positivity),
    show 0 ≤ L^2 * pairSize p^(j₀+1) * pairSize p^2 * ‖shift p σ‖^2 by positivity]

theorem cost_bound (hf : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    cost j₀ f (p,σ) ≤ 3*C^2*L^2 * (pairBell a p * pairSize p ^ (j₀+1+3)) *
      (1-cosine p σ) := by
  have hi : 0 ≤ pairBell a p := (exp_pos _).le
  refine (mul_le_mul (hf.bounds.pair_upper p) (gain_bound j₀ hf p σ)
    (gain_nonneg j₀ f p _) (by positivity)).trans_eq ?_
  ring

theorem cost_integrable (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (cost j₀ f) (full b γ).law := by
  refine grazing_integrable (m₀ := j₀+1+3) hb hf.bounds.decay hγ (measurable_cost j₀ hf)
    (by positivity : 0 ≤ 3*C^2*L^2) (fun x => ?_)
  rw [abs_of_nonneg (cost_nonneg j₀ hf.density _)]
  exact cost_bound j₀ hf _ _

end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
