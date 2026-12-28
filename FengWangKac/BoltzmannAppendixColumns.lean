import FengWangKac.BoltzmannAppendixContactReduction

/-! # Frame coordinates for differentiation with the collision partner fixed -/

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
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}

def ray (F : Frame) := frameMap F (basis 0)
def side (F : Frame) := frameMap F (basis 1)
def normal (F : Frame) := frameMap F (basis 2)

@[fun_prop] theorem ray_continuous : Continuous ray :=
  frame_apply_continuous.comp (continuous_id.prodMk continuous_const)

@[fun_prop] theorem side_continuous : Continuous side :=
  frame_apply_continuous.comp (continuous_id.prodMk continuous_const)

@[fun_prop] theorem normal_continuous : Continuous normal :=
  frame_apply_continuous.comp (continuous_id.prodMk continuous_const)

@[simp] theorem ray_norm (F : Frame) : ‖ray F‖ = 1 :=
  ((frameMap F).norm_map _).trans (norm_basis _)

@[simp] theorem side_norm (F : Frame) : ‖side F‖ = 1 :=
  ((frameMap F).norm_map _).trans (norm_basis _)

@[simp] theorem normal_norm (F : Frame) : ‖normal F‖ = 1 :=
  ((frameMap F).norm_map _).trans (norm_basis _)

@[simp] theorem ray_side (F : Frame) : ⟪ray F,side F⟫_ℝ = 0 := by
  simp [ray,side,basis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

@[simp] theorem side_ray (F : Frame) : ⟪side F,ray F⟫_ℝ = 0 :=
  (real_inner_comm _ _).trans (ray_side F)

@[simp] theorem ray_normal (F : Frame) : ⟪ray F,normal F⟫_ℝ = 0 := by
  simp [ray,normal,basis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

@[simp] theorem side_normal (F : Frame) : ⟪side F,normal F⟫_ℝ = 0 := by
  simp [side,normal,basis,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

theorem resolve_basis (ξ : Velocity) :
    ⟪ξ,basis 0⟫_ℝ • basis 0 + ⟪ξ,basis 1⟫_ℝ • basis 1 +
      ⟪ξ,basis 2⟫_ℝ • basis 2 = ξ := by
  ext i
  fin_cases i <;> simp [basis,EuclideanSpace.inner_single_right,EuclideanSpace.single_apply]

theorem resolve (F : Frame) (ξ : Velocity) :
    ⟪ξ,ray F⟫_ℝ • ray F + ⟪ξ,side F⟫_ℝ • side F + ⟪ξ,normal F⟫_ℝ • normal F = ξ := by
  obtain ⟨η,rfl⟩ := (frameMap F).surjective ξ
  simpa only [ray,side,normal,map_add,map_smul,LinearIsometryEquiv.inner_map_map] using
    congrArg (frameMap F) (resolve_basis η)

theorem columns_sq (F : Frame) (ξ : Velocity) :
    ⟪ξ,ray F⟫_ℝ^2 + ⟪ξ,side F⟫_ℝ^2 + ⟪ξ,normal F⟫_ℝ^2 = ‖ξ‖^2 := by
  have he := congrArg (fun y => ⟪ξ,y⟫_ℝ) (resolve F ξ)
  simpa only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,← sq] using he

theorem spoke_ray (x : Spin) : spoke x 0 = x.1 • ray x.2 := by rw [spoke,circle_zero]; rfl

theorem tangent_side (x : Spin) : spinTangent x = x.1 • side x.2 := by
  rw [spinTangent,spoke,circle,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_smul,one_smul,zero_add]
  rfl

theorem spoke_columns (x : Spin) (θ : ℝ) :
    spoke x θ = cos θ • spoke x 0 + sin θ • spinTangent x := by
  rw [spoke_ray,tangent_side,spoke,circle,map_add,map_smul,map_smul]
  change x.1 • (cos θ • ray x.2 + sin θ • side x.2) = _
  module

theorem kick_columns (x : Spin) (θ : ℝ) :
    kick θ x = ((cos θ - 1)/2) • spoke x 0 + (sin θ/2) • spinTangent x := by
  rw [kick,spoke_columns x θ]
  module

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
