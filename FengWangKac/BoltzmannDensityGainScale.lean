import FengWangKac.BoltzmannDensityGainAverage

/-! # Choosing the averaging radius from the critical Morrey estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace DensityGain
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open Fisher.LocalCap.Nested.Endpoint.Polynomial
variable {ξ : Velocity} {j₀ : ℕ} {g₀ : ℝ → ℝ} {g₁ : ℕ → Velocity → ℝ}
variable {p₁ p₂ Z₁ W₃ : ℝ}

def radius (κ H M : ℝ) := (4*H/M^2)^κ

theorem radius_pos (hH : 0 < H) (hM : 0 < M) (κ : ℝ) : 0 < radius κ H M := by
  unfold radius
  positivity

theorem radius_eq (hκ : κ*(1-ν₀) = 1) (hH : 0 < H) (hM : 0 < M)
    (he : r = radius κ H M) :
    r^(2+ν₀)*H ≤ π*4/3*r^3*(M^2/2/2) := by
  have hr : 0 < r := he.symm ▸ radius_pos hH hM κ
  have hh : r^(1-ν₀) = 4*H/M^2 := by
    rw [he,radius,← Real.rpow_mul (by positivity),hκ,Real.rpow_one]
  have ht : r^(2+ν₀)*r^(1-ν₀) = r^3 := by
    rw [← Real.rpow_add hr,show 2+ν₀+(1-ν₀) = 3 by ring]
    norm_cast
  rw [hh,← mul_div_assoc,div_eq_iff (by positivity)] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (show 1 ≤ π*4/3 by linarith [Real.two_le_pi])
    (by positivity : 0 ≤ r^3*M^2)]

theorem cancellation (hH : 0 < H) (hM : 0 < M) (κ I : ℝ) :
    (M^2)^(2*κ) * (2*((radius κ H M)^2*I)) = 2*(4*H)^(2*κ)*I := by
  rw [radius,← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [mul_comm κ,Real.div_rpow (by positivity) (by positivity)]
  field_simp

/-- The profile is the square root of the possibly weighted density. -/
def Mass (g : Velocity → ℝ) (ν₀ H : ℝ) : Prop :=
  ∀ r > (0:ℝ), ∀ v, Morrey.mass v r (fun w => g w^2) ≤ r^(2+ν₀)*H

theorem scaled (hg : ContDiff ℝ 1 g) (h₀ : Integrable (fun v => g v^2))
    (hI : Expected volume (energyDensity g) I)
    (hκ : κ*(1-ν₀) = 1) (hH : 0 < H) (hM : 0 < M) (hm : Mass g ν₀ H) :
    Expected volume (fun v => (M^2)^(2*κ)*excessAt g (M^2/2) v) (2*(4*H)^(2*κ)*I) := by
  rw [← cancellation hH hM]
  exact (estimate hg h₀ hI (radius_pos hH hM κ) (by positivity)
    (fun v => (hm _ (radius_pos hH hM κ) v).trans (radius_eq hκ hH hM rfl))).scale (by positivity)

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
