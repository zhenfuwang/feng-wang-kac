import FengWangKac.BoltzmannAppendixRatioTaylor

/-! # Horizontal changes of the collision frame and the second variation of the kick -/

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

def transverse (F : Frame) (η : Velocity) := η - ⟪η,ray F⟫_ℝ • ray F

theorem transverse_sq (F : Frame) (η : Velocity) :
    ‖transverse F η‖^2 = ‖η‖^2 - ⟪η,ray F⟫_ℝ^2 := by
  rw [transverse,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,ray_norm,mul_one,sq_abs,
    real_inner_smul_right]
  ring

theorem transverse_le (F : Frame) (η : Velocity) : ‖transverse F η‖ ≤ ‖η‖ :=
  le_of_sq_le_sq ((transverse_sq F η).le.trans (sub_le_self _ (sq_nonneg _))) (norm_nonneg _)

/-- The mixed derivative comes from transporting the axis before differentiating
the moving transverse direction. Only its average and size will be used. -/
def curvature (F : Frame) (ξ η : Velocity) :=
  ⟪ξ,transverse F η⟫_ℝ • side F - ⟪ξ,side F⟫_ℝ • transverse F η

def acceleration (x : Spin) (θ : ℝ) (ξ η : Velocity) :=
  (sin θ/(2*x.1)) • curvature x.2 ξ η

theorem curvature_le (F : Frame) (ξ η : Velocity) :
    ‖curvature F ξ η‖ ≤ 2*‖ξ‖*‖η‖ := by
  rw [curvature]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,side_norm,mul_one]
  have h₀ := abs_real_inner_le_norm ξ (transverse F η)
  have h₁ := abs_real_inner_le_norm ξ (side F)
  rw [side_norm,mul_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg (transverse F η))
  have h₃ := mul_le_mul_of_nonneg_left (transverse_le F η) (norm_nonneg ξ)
  linarith only [h₀,h₂,h₃]

theorem acceleration_le (hx : 0 < z₀.1) (hθ : FoldAngle θ) (hξ : ‖ξ‖ = 1)
    (hη : ‖η‖ = 1) :
    ‖acceleration z₀ θ ξ η‖ ≤ sin θ / z₀.1 := by
  have hs := hθ.sin_nonneg
  rw [acceleration,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ sin θ/(2*z₀.1))]
  refine (mul_le_mul_of_nonneg_left (curvature_le _ _ _) (by positivity)).trans_eq ?_
  rw [hξ,hη]
  ring

theorem acceleration_small (hx : 0 < z₀.1) (hθ : FoldAngle θ) (hξ : ‖ξ‖ = 1)
    (hη : ‖η‖ = 1) : ‖acceleration z₀ θ ξ η‖ ≤ θ / z₀.1 :=
  (acceleration_le hx hθ hξ hη).trans (div_le_div_of_nonneg_right (Real.sin_le hθ.1.le) hx.le)

theorem acceleration_bound (hx : 0 < z₀.1) (hθ : FoldAngle θ) (hξ : ‖ξ‖ = 1)
    (hη : ‖η‖ = 1) : ‖acceleration z₀ θ ξ η‖ ≤ 1 / z₀.1 :=
  (acceleration_le hx hθ hξ hη).trans (div_le_div_of_nonneg_right (sin_le_one θ) hx.le)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
