import FengWangKac.BoltzmannAccumulatedIteration

/-! # Comparing the integrated tail and the critical distribution threshold -/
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

theorem critical_edge (hM : 0 < M) (hη : 0 < η) (he : e = ν₀/h)
    (T H : ℝ) : edge T H h ν₀ η M = T - (H*η^e)/M^e := by
  rw [edge,rad,← Real.rpow_mul (by positivity : 0 ≤ η/M),
    show 1/h*ν₀ = e by rw [he]; ring,Real.div_rpow hη.le hM.le,mul_div_assoc]

theorem decay_price (hA : 0 < A) (hu : 0 < U)
    (hM : U ≤ M) (hx : c*X ≤ A*U) (hj : 0 < j)
    (hV : V₀ ∈ Ico 1 (M^(3*j)⁻¹)) (he : Q = P+3) (e : ℝ) :
    c/M^e * (X*U*M^(1-Q)) ≤ A*V₀^(-(3*j))*M^(1-P-e) := by
  have hm := hu.trans_le hM
  have hv := one_pos.trans_le hV.1
  have hz : M⁻¹ ≤ V₀^(-(3*j)) := by
    rw [Real.rpow_neg hv.le]
    exact (inv_le_inv₀ hm (by positivity)).mpr
      ((Real.rpow_le_rpow hv.le hV.2.le (by positivity)).trans_eq
        (Real.rpow_inv_rpow hm.le (by positivity)))
  have hl : c*X*U ≤ A*M^2 := by
    refine (mul_le_mul_of_nonneg_right hx hu.le).trans ?_
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hM 2) hA.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hA.le) (by positivity))
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ M^(1-Q-e))) (le_of_eq ?_))
  · rw [Real.rpow_sub hm (1-Q) e]
    ring
  rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add hm,mul_assoc,← Real.rpow_neg_one,
    ← Real.rpow_add hm,he]
  congr 2
  push_cast
  ring

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
