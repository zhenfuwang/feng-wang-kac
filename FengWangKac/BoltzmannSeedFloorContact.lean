import FengWangKac.BoltzmannSeedFloorSpread

/-! # Contact with a translated parabolic cap including the small-radius curvature cost -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace Seed
open Relaxation

def curvature (R : ℝ) := 1+(R^2)⁻¹

theorem curvature_one (R : ℝ) : 1 ≤ curvature R := le_add_of_nonneg_right (by positivity)

theorem contact (hf : PositiveDensity f) (hR : 0 < R) (hd : 0 ≤ d)
    (hv : f v - d*Spread.cap R (v-y) < 0)
    (hm : ∀ w, f v - d*Spread.cap R (v-y) ≤ f w - d*Spread.cap R (w-y)) :
    ‖v-y‖ < R ∧ Touch f v (d*curvature R) := by
  have hh : ‖v-y‖ < R := by
    by_contra! he
    rw [Spread.cap_zero hR he,mul_zero,sub_zero] at hv
    exact hv.not_ge (hf.pos v).le
  refine ⟨hh,(sub_neg.mp hv).le.trans (mul_le_mul_of_nonneg_left
    ((Spread.cap_le _ _).trans (curvature_one _)) hd),fun z => ?_⟩
  have hi (w : Velocity) : f v - d*(1-‖v-y‖^2/R^2) ≤ f w - d*(1-‖w-y‖^2/R^2) := by
    rw [← Spread.cap_eq hR hh.le]
    exact (hm w).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hd) _)
  have he : ‖v+z-y‖^2+‖v-z-y‖^2 = 2*‖v-y‖^2+2*‖z‖^2 := by
    rw [add_sub_right_comm,sub_right_comm v z y,norm_add_sq_real (v-y) z,norm_sub_sq_real (v-y) z]
    ring
  have he' := congrArg (fun a => d*(a/R^2)) he
  unfold curvature
  simp only [div_eq_mul_inv] at he' hi
  linarith only [hi (v+z),hi (v-z),he',mul_nonneg hd (sq_nonneg ‖z‖)]

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
