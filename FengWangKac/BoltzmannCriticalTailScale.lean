import FengWangKac.BoltzmannCriticalTailBand

/-! # Exact rescaling of the angular window and velocity cutoff at the critical index -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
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

open HighTail (index index_mem)

def radius (L z M P : ℝ) := L*z^((1:ℝ)/3)*M^(-P/3)
def cutoff (δ z P : ℝ) := (δ/z)^(3*P)⁻¹

theorem radius_pos (hL : 0 < L) (hz : 0 < z) (hM : 0 < M) (P : ℝ) :
    0 < radius L z M P := by unfold radius; positivity

theorem radius_cube (hz : 0 < z) (hM : 0 < M) (L P : ℝ) :
    radius L z M P ^ 3 = L^3*z*M^(-P) := by
  unfold radius
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hz.le,← Real.rpow_mul_natCast hM.le]
  push_cast
  rw [show (1:ℝ)/3*3 = 1 by norm_num,Real.rpow_one,div_mul_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]

theorem radius_cost (hL : 0 < L) (hz : 0 < z) (hM : 0 < M) (P ν₀ : ℝ) :
    ((radius L z M P)⁻¹)^ν₀ = L^(-ν₀)*z^(-ν₀/3)*M^(P*ν₀/3) := by
  rw [Real.inv_rpow (radius_pos hL hz hM P).le,← Real.rpow_neg (radius_pos hL hz hM P).le]
  unfold radius
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hL.le (by positivity),
    ← Real.rpow_mul hz.le,← Real.rpow_mul hM.le,show 1/3*(-ν₀) = -ν₀/3 by ring,
    show -P/3*(-ν₀) = P*ν₀/3 by ring]

theorem cutoff_one (hz : 0 < z) (hd : z ≤ δ) (hP : 0 < P) :
    1 ≤ cutoff δ z P :=
  Real.one_le_rpow ((one_le_div hz).mpr hd) (by positivity : 0 ≤ (3*P)⁻¹)

theorem cutoff_payment (hδ : 0 < δ) (hz : 0 < z) (hP : 0 < P) :
    δ*(cutoff δ z P)^(-(3*P)) = z := by
  rw [cutoff,Real.rpow_neg (by positivity),Real.rpow_inv_rpow (by positivity) (by positivity)]
  field_simp

theorem cutoff_cube (hδ : 0 < δ) (hz : 0 < z) (hP : 0 < P) :
    (cutoff δ z P)^3 = δ^(1/P)*z^(-(1/P)) := by
  rw [cutoff,← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [show (3*P)⁻¹*3 = 1/P by field_simp,Real.div_rpow hδ.le hz.le,Real.rpow_neg hz.le,
    div_eq_mul_inv]

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
