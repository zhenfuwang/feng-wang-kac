import FengWangKac.BoltzmannAccumulatedBarrier
import FengWangKac.BoltzmannAccumulatedContact

/-! # An integrating factor controlled only by the total time integral -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}

/-- A single continuous majorant can depend on the lowest radius a and on T. -/
structure Covers (u : ℝ → Velocity → ℝ) (γ j ν₀ T H a : ℝ) (F₁ : ℝ → ℝ) : Prop where
  cont : Continuous F₁
  nonneg : ∀ t, 0 ≤ F₁ t
  bound : ∀ r ∈ Icc a 1, ∀ t ∈ Ioo (T-H*r^ν₀) T, 0 ≤ t → Controls (u t) γ j r (F₁ t)

def budget (X K : ℝ) (F₁ : ℝ → ℝ) (t : ℝ) :=
  X * exp (K * ∫ y in (0:ℝ)..t, F₁ y)

theorem budget_pos (hX : 0 < X) (K : ℝ) (F₁ : ℝ → ℝ) (t : ℝ) :
    0 < budget X K F₁ t := mul_pos hX (exp_pos _)

theorem budget_lower (hX : 0 < X) (hK : 0 < K) (hn : ∀ t, 0 ≤ F₁ t) (ht : 0 ≤ t) :
    X ≤ budget X K F₁ t := le_mul_of_one_le_right hX.le
  (Real.one_le_exp (mul_nonneg hK.le (intervalIntegral.integral_nonneg ht fun t _ => hn t)))

theorem budget_deriv (X K : ℝ) (hc : Continuous F₁) (t : ℝ) :
    HasDerivAt (budget X K F₁) (K*F₁ t*budget X K F₁ t) t := by
  have hi := ((((CriticalWindow.primitive hc 0 t).const_mul K).exp).const_mul X)
  convert hi using 1
  unfold budget
  ring

theorem budget_upper (hX : 0 < X) (hK : 0 < K)
    (hc : Continuous F₁) (hn : ∀ t, 0 ≤ F₁ t) (hu : 0 < U)
    (h : K*(∫ y in (0:ℝ)..T, F₁ y) ≤ log U) (ht : t ∈ Icc 0 T) :
    budget X K F₁ t ≤ X*U := by
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t T)
  have hs := intervalIntegral.integral_nonneg (μ := volume) ht.2 (fun y _ => hn y)
  refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (show _ ≤ log U from ?_)).trans_eq (exp_log hu)) hX.le
  exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hs).trans_eq hi) hK.le).trans h

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
