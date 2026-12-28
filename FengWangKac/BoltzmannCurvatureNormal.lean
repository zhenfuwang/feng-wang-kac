import FengWangKac.BoltzmannFisherSphere
import FengWangKac.BoltzmannAppendixColumns

/-! # The projected rotation gradient in a moving orthonormal frame -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Curvature
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Appendix.Regularized Appendix.Regularized.Transport Higher

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
variable {U₀ V₀ : Frame} {F₀ : Velocity → Velocity → ℝ} {d₁ d₂ : Direction} {i : Fin 3}

open scoped Matrix

theorem triple (v w z : Velocity) : ⟪cross v w,z⟫_ℝ = ⟪cross w z,v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  change z.ofLp ⬝ᵥ (v.ofLp ⨯₃ w.ofLp) = v.ofLp ⬝ᵥ (w.ofLp ⨯₃ z.ofLp)
  exact triple_product_permutation _ _ _

theorem ortho_left (v w : Velocity) : ⟪cross v w,v⟫_ℝ = 0 := by
  rw [triple,triple,cross_self_eq_zero,inner_zero_left]

theorem ortho_right (v w : Velocity) : ⟪cross v w,w⟫_ℝ = 0 := by
  rw [triple,cross_self_eq_zero,inner_zero_left]

theorem oriented (U : Frame) : ⟪cross (side U) (ray U),normal U⟫_ℝ^2 = 1 := by
  have hi := columns_sq U (cross (side U) (ray U))
  simpa only [ortho_left,ortho_right,zero_pow (by decide : 2 ≠ 0),zero_add,cross_norm_sq,
    side_norm,ray_norm,side_ray,one_pow,mul_one,sub_zero] using hi

theorem projection (U : Frame) (v : Velocity) :
    ⟪cross (ray U) v,side U⟫_ℝ^2 = ⟪v,normal U⟫_ℝ^2 := by
  have hh := resolve U (cross (side U) (ray U))
  rw [ortho_left,ortho_right,zero_smul,zero_smul,zero_add,zero_add] at hh
  rw [triple,triple,← hh,real_inner_smul_left,mul_pow,oriented,one_mul,real_inner_comm]

end Curvature

end FengWangKac.Boltzmann
