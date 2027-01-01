import FengWangKac.BoltzmannApproxCapsLoss
import FengWangKac.BoltzmannHSEoFast

/-! # Absorption of a bounded collision frequency at a moderate velocity maximum -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ApproximationHeight
open Partial Fisher.LocalCap ApproximationCaps

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {K' : ℝ}

theorem absorb (hν : 0 < ν₀) (hM : 1 ≤ M) (hx : 0 < X) (hu : X ≤ M^(ν₀/5))
    (hP : 0 < P) (hY : 0 < Y) (hD : 0 < D) (hS : 0 < s) (hl : L ≤ P)
    (ht : (4*P*Y+2)/(D*s) ≤ M^(ν₀/5))
    (hq : 2*H ≤ 4*(M*L)*Y - (D*M^ν₀)*(s*M/X^3)) :
    H ≤ -(M^(1+ν₀/5)) := by
  let z := M^(ν₀/5)
  have hp := zero_lt_one.trans_le hM
  have hz : 1 ≤ z := Real.one_le_rpow hM (by positivity)
  have hz₀ := zero_lt_one.trans_le hz
  have he : M^ν₀ = z^5 := by
    unfold z
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1
    push_cast
    ring
  have h₁ : 4*P*Y+2*z ≤ D*s*z^2 := by
    have hh : 4*P*Y+2 ≤ z*(D*s) := (div_le_iff₀ (by positivity)).mp ht
    linarith only [mul_le_mul_of_nonneg_right hh hz₀.le,
      le_mul_of_one_le_right (show 0 ≤ 4*P*Y by positivity) hz]
  have h₂ : D*s*z^2*M ≤ (D*M^ν₀)*(s*M/X^3) := by
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (by positivity : 0 ≤ s*M) (by positivity) (pow_le_pow_left₀ hx.le hu 3)) (by positivity))
    change _ ≤ (D*z^5)*(s*M/z^3)
    exact le_of_eq (by field_simp)
  rw [Real.rpow_add hp,Real.rpow_one]
  change H ≤ -(M*z)
  linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,
    mul_le_mul_of_nonneg_right hl (mul_pos hp hY).le,h₂,hq]

end ApproximationHeight
end FengWangKac.Boltzmann.Continuation.Viscosity
