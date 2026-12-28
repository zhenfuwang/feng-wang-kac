import FengWangKac.BoltzmannAppendixBilinearGap

/-! # Controlling the lifted bilinear form by half of its directional deficit -/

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
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

theorem rotation_orthogonal (x : Spin) (θ : ℝ) (ξ : Velocity) :
    ⟪ξ,rotation x θ ξ⟫_ℝ = 0 := by
  rw [rotation,real_inner_smul_right,twist_perp,mul_zero]

theorem rotation_bound (x : Spin) (hθ : FoldAngle θ) (hξ : ‖ξ‖ = 1) :
    ‖rotation x θ ξ‖ ≤ 2*θ := by
  rw [rotation,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((twist_le _ _).trans_eq hξ)).trans
    (hθ.half_tan.trans (mul_le_mul_of_nonneg_left (Real.sin_le hθ.1.le) zero_le_two))

theorem drift_bound (hx : 0 < z₀.1) (hθ : FoldAngle θ) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    ‖liftDrift z₀ θ ξ η‖ ≤ 4*θ/z₀.1 := by
  rw [liftDrift,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
  have hh := curvature_le z₀.2 ξ η
  rw [hξ,hη,mul_one,mul_one] at hh
  refine (mul_le_mul (hθ.half_tan.trans (mul_le_mul_of_nonneg_left (Real.sin_le hθ.1.le) zero_le_two))
    (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hx.le)) (by positivity)
    (mul_nonneg zero_le_two hθ.1.le)).trans_eq ?_
  ring

theorem gap_young (ha : 0 ≤ a) (hd : 0 ≤ d) (t : ℝ) :
    t*√(2*a*d) ≤ d/2 + t^2*a := by
  rw [Real.sqrt_mul (mul_nonneg zero_le_two ha)]
  have hs := sq_nonneg (t*√(2*a) - √d)
  rw [sub_sq,mul_pow,sq_sqrt hd,sq_sqrt (by positivity : 0 ≤ 2*a)] at hs
  linarith only [hs]

theorem rotated_bend (hw : Weight f c C s A) (ha : BendTouch f C s K v ξ η)
    (z : Velocity) (x : Spin) (hθ : FoldAngle θ) :
    bend f z (lift x θ ξ) (lift x θ η) / K ≤
      height C s f z - shortage f C s K ξ η z / 2 + 20 * height C s f z * θ^2 := by
  have hK := ha.positive_level
  have hg : 0 ≤ K*rowGap f C s K ξ η z := mul_nonneg hK.le (sqrt_nonneg _)
  have hl := ha.left_row z (rotation x θ ξ)
  have hr := ha.right_row z (rotation x θ η)
  rw [rotation_orthogonal,mul_zero,sub_zero] at hl hr
  have he := (le_abs_self _).trans (hl.trans
    (mul_le_mul_of_nonneg_left (rotation_bound x hθ ha.left) hg))
  have hh := (le_abs_self _).trans (hr.trans
    (mul_le_mul_of_nonneg_left (rotation_bound x hθ ha.right) hg))
  have hp := hw.positive z
  have ht := hθ.1
  have hb := (le_abs_self _).trans (bend_eval ha.cap z (rotation x θ ξ) (rotation x θ η))
  have hj : bend f z (rotation x θ ξ) (rotation x θ η) ≤ K*height C s f z*(2*θ)*(2*θ) := by
    refine hb.trans ?_
    gcongr
    · exact rotation_bound x hθ ha.left
    exact rotation_bound x hθ ha.right
  have hy := gap_young hp.le (ha.shortage_nonneg z) (4*θ)
  have hm : K * shortage f C s K ξ η z = K * height C s f z - bend f z ξ η := by
    rw [shortage,mul_sub,mul_div_cancel₀ _ hK.ne']
  rw [div_le_iff₀ hK]
  simp only [lift,map_add,ContinuousLinearMap.add_apply]
  unfold rowGap at he hh
  linarith only [he,hh,hj,hm,mul_le_mul_of_nonneg_left hy hK.le]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
