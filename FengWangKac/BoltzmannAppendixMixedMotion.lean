import FengWangKac.BoltzmannAppendixMovingField

/-! # Commutation and the four terms in the mixed moving-frame derivative -/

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
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

theorem derivative_along (hΦ : ContDiff ℝ 2 Φ) (y d : RayPoint) :
    Along y d (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) y d) :=
  Along.of_diff ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl y) d

theorem second_symmetry (hΦ : ContDiff ℝ 2 Φ) (y d e : RayPoint) :
    fderiv ℝ (fderiv ℝ Φ) y d e = fderiv ℝ (fderiv ℝ Φ) y e d :=
  hΦ.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) d e

theorem fixed_derivative (hΦ : ContDiff ℝ 2 Φ) (ξ : Velocity) (y d : RayPoint) :
    fderiv ℝ (fixed Φ ξ) y d = fderiv ℝ (fderiv ℝ Φ) y d (translate ξ) := by
  exact ((derivative_along hΦ y d).clm (Along.const _ _ (translate ξ))).value.trans
    (by rw [map_zero,add_zero])

theorem commutation (hΦ : ContDiff ℝ 2 Φ) (γ : ℝ) (ξ η : Velocity) (hy : y.2.1 ≠ 0) :
    moving (fixed Φ η) γ ξ y = fixed (moving Φ γ ξ) η y := by
  have h₁ := (derivative_along hΦ y _).clm (steer_fixed ξ η hy)
  have h₂ := ((Along.const _ _ γ).mul (normal_fixed ξ η hy)).mul
    (Along.of_diff (hΦ.differentiable (by norm_num) y) _)
  have he := (h₁.add h₂).value
  change fixed (moving Φ γ ξ) η y = _ at he
  rw [he,moving,fixed_derivative hΦ,second_symmetry hΦ _ _ (translate η),fixed]
  simp

theorem radial_node (γ : ℝ) (v ξ : Velocity) (hx : 0 < z₀.1) :
    γ * normalRatio ξ (node v z₀) = radialOne γ z₀ ξ := by
  rw [normalRatio_node _ _ hx,radialOne,mul_div_assoc]

def steered (Φ : RayField) (ξ : Velocity) (y : RayPoint) :=
  fderiv ℝ Φ y (steerVector ξ y)

theorem moving_node (Φ : RayField) (γ : ℝ) (v ξ : Velocity) (hx : 0 < z₀.1) :
    moving Φ γ ξ (node v z₀) =
      steered Φ ξ (node v z₀) + radialOne γ z₀ ξ * Φ (node v z₀) := by
  rw [moving,radial_node _ _ _ hx,steered]

def twiceSteered (Φ : RayField) (v ξ η : Velocity) (x : Spin) :=
  fderiv ℝ (fderiv ℝ Φ) (node v x) (steerVector ξ (node v x)) (steerVector η (node v x)) +
    fderiv ℝ Φ (node v x) (0,0,x.1⁻¹ • curvature x.2 ξ η)

theorem twice_moving (hΦ : ContDiff ℝ 2 Φ) (γ : ℝ) (v ξ η : Velocity) (hx : 0 < z₀.1) :
    moving (moving Φ γ ξ) γ η (node v z₀) =
      twiceSteered Φ v ξ η z₀ + radialOne γ z₀ ξ * steered Φ η (node v z₀) +
        radialOne γ z₀ η * steered Φ ξ (node v z₀) + radialTwo γ z₀ ξ η * Φ (node v z₀) := by
  have h₁ := (derivative_along hΦ _ _).clm (steer_along v ξ η hx)
  have h₂ := (radial_motion γ v ξ η hx).mul
    (Along.of_diff (hΦ.differentiable (by norm_num) _) _)
  have he := (h₁.add h₂).value
  change steered (moving Φ γ ξ) η (node v z₀) = _ at he
  rw [moving_node _ _ _ _ hx,he,moving_node _ _ _ _ hx,radial_node _ _ _ hx,
    second_symmetry hΦ _ (steerVector η _) (steerVector ξ _)]
  unfold twiceSteered steered
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
