import FengWangKac.BoltzmannAppendixFramePlane

/-! # The two rotations used in angular integration by parts -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

/-- In the first plane both sampled columns move. In the second plane
the transverse column is fixed. -/
def plane (i : Bool) (F : Frame) := if i then side F else normal F
def axisAt (i : Bool) (F : Frame) := arc (ray F) (plane i F)
def tangentAt (i : Bool) (F : Frame) := tangent (ray F) (plane i F)
def sideAt (i : Bool) (F : Frame) (t : ℝ) := if i then tangentAt i F t else side F
def sideRate (i : Bool) (F : Frame) (t : ℝ) := if i then -(axisAt i F t) else 0

theorem axis_derivative (i : Bool) (F : Frame) (t : ℝ) :
    HasDerivAt (axisAt i F) (tangentAt i F t) t := arc_derivative _ _ _

theorem side_derivative (i : Bool) (F : Frame) (t : ℝ) :
    HasDerivAt (sideAt i F) (sideRate i F t) t := by
  cases i
  · exact hasDerivAt_const _ _
  exact tangent_derivative _ _ _

theorem auxiliary_derivative (i : Bool) (F : Frame) (t : ℝ) :
    HasDerivAt (tangentAt i F) (-(axisAt i F t)) t := tangent_derivative _ _ _

@[simp] theorem axisAt_zero (i : Bool) (F : Frame) : axisAt i F 0 = ray F := arc_zero _ _
@[simp] theorem tangentAt_zero (i : Bool) (F : Frame) : tangentAt i F 0 = plane i F := tangent_zero _ _
@[simp] theorem sideAt_zero (i : Bool) (F : Frame) : sideAt i F 0 = side F := by
  cases i <;> simp [sideAt,plane]

theorem rotate_path (i : Bool) (t : ℝ) : ∃ V : Frame, ∀ F : Frame,
    ray (F*V) = axisAt i F t ∧ side (F*V) = sideAt i F t ∧ plane i (F*V) = tangentAt i F t := by
  have h₀ : ⟪basis 0,basis 1⟫_ℝ = 0 := by
    simp [basis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]
  have h₁ : ⟪basis 2,basis 0⟫_ℝ = 0 := by
    simp [basis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]
  have h₂ : ⟪basis 1,basis 2⟫_ℝ = 0 := by
    simp [basis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]
  cases i
  · obtain ⟨V,hv,hw,hz⟩ := rotate_axes (norm_basis 0) (norm_basis 2)
      ((real_inner_comm _ _).trans h₁) ((real_inner_comm _ _).trans h₀) h₂ t
    exact ⟨V,fun F => by
      simp [ray,side,plane,normal,axisAt,tangentAt,sideAt,frame_mul,hv,hw,hz,arc,tangent]⟩
  obtain ⟨V,hv,hw,hz⟩ := rotate_axes (norm_basis 0) (norm_basis 1)
    h₀ h₁ ((real_inner_comm _ _).trans h₂) t
  exact ⟨V,fun F => by
    simp [ray,side,plane,axisAt,tangentAt,sideAt,frame_mul,hv,hw,arc,tangent]⟩

theorem axis_unit (i : Bool) (F : Frame) (t : ℝ) : ‖axisAt i F t‖ = 1 := by
  obtain ⟨V,hV⟩ := rotate_path i t
  rw [← (hV F).1,ray_norm]

theorem rotation_average (i : Bool) (t : ℝ) (G : Velocity → Velocity → Velocity → ℝ) :
    (∫ F, G (axisAt i F t) (sideAt i F t) (tangentAt i F t) ∂uniformFrame) =
      ∫ F, G (ray F) (side F) (plane i F) ∂uniformFrame := by
  obtain ⟨V,hV⟩ := rotate_path i t
  have he := integral_mul_right_eq_self (μ := uniformFrame)
    (fun F => G (ray F) (side F) (plane i F)) V
  simpa only [fun F => (hV F).1,fun F => (hV F).2.1,fun F => (hV F).2.2] using he

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
