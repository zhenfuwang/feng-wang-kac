import FengWangKac.BoltzmannCoerciveSequence

/-! # Summable reconstruction errors and almost everywhere convergence of the production -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

namespace Vanishing
variable (d : Vanishing c C a A g seq scale)
include d

theorem residual_integrable (hR : 1 ≤ R) (n : ℕ) :
    Integrable (squareOn R (residual (logs g seq scale n))) := by
  obtain ⟨_,_,hh⟩ := approximation (d.trial 0).base.lower_pos (d.trial 0).base.exponent hR
  exact (hh (d.trial n)).integrable

theorem residual_summable (hR : 1 ≤ R) :
    Summable (fun n => ∫ v, squareOn R (residual (logs g seq scale n)) v) := by
  obtain ⟨K,_,hh⟩ := approximation (d.trial 0).base.lower_pos (d.trial 0).base.exponent hR
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg (squareOn_nonneg _ _))
    (fun n => (hh (d.trial n)).le) (d.finite.mul_left K)

theorem cost_ae : ∀ᵐ e ∂events, Tendsto
    (fun n => scale n ^ 2 * cost (seq n) e) atTop (𝓝 0) := by
  have hi (n : ℕ) := (d.trial n).prod_int.const_mul (scale n ^ 2)
  have hp (n : ℕ) (e : Event) : 0 ≤ scale n ^ 2 * cost (seq n) e :=
    mul_nonneg (sq_nonneg _) (cost_nonneg (d.trial n).law e)
  obtain ⟨_,_,he⟩ := Ito.summable_control hi hp (by
    simp_rw [integral_const_mul]
    exact d.finite)
  exact he.mono fun _ h => h.1.tendsto_atTop_zero

end Vanishing

end HardRelaxation

end FengWangKac.Boltzmann
