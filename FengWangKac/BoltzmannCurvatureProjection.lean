import FengWangKac.BoltzmannCurvatureNormal
import FengWangKac.BoltzmannCurvatureDifference

/-! # Rotation invariance converts the curvature term to directional energy -/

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

def projected (g : Velocity → ℝ) (v w : Velocity) :=
  exp (g v) * ⟪cross v (gradient g v),w⟫_ℝ^2

theorem root_sq (g : Velocity → ℝ) (v : Velocity) : root g v ^ 2 = exp (g v) := by
  rw [root,sq,← Real.exp_add,add_halves]

theorem projected_eq (g : Velocity → ℝ) (s : ℝ) (U : Frame) :
    projected g (frameMap U pole) (frameMap U (Boltzmann.circle s)) =
      (4*sin s^2) * energy g (ray U) (normal U) := by
  have he : frameMap U (Boltzmann.circle s) = cos s • ray U + sin s • side U := by
    rw [Boltzmann.circle,map_add,map_smul,map_smul]
    rfl
  rw [he]
  change projected g (ray U) _ = _
  rw [projected,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    ortho_left,mul_zero,zero_add,mul_pow,projection,energy,speed,mul_pow,root_sq]
  ring

theorem projected_mean (g : Velocity → ℝ) (s : ℝ) :
    mean (projected g) pole (Boltzmann.circle s) =
      (4*sin s^2) * mean (energy g) pole equator := by
  have he : (∫ U, energy g (ray U) (normal U) ∂uniformFrame) = mean (energy g) pole equator :=
    frame_integral ((norm_basis 0).trans (unit_norm pole).symm)
      ((norm_basis 2).trans (unit_norm equator).symm)
      (by rw [show ⟪(pole : Velocity),(equator : Velocity)⟫_ℝ = 0 from pole_equator]
          simp [basis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]) (energy g)
  rw [← he,mean]
  simp_rw [projected_eq,integral_const_mul]

theorem jump_bound (hg : ContDiff ℝ 2 g) (he : ∀ v, g (-v) = g v) (s : ℝ) :
    4 * mean (jump g) pole (Boltzmann.circle s) ≤ mean (projected g) pole (Boltzmann.circle s) := by
  rw [projected_mean]
  linarith only [difference hg he s]

end Curvature

end FengWangKac.Boltzmann
