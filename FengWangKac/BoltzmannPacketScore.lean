import FengWangKac.BoltzmannPacketShape

/-! # Sharp first and second logarithmic derivative bounds for individual packets -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}

theorem derivative_smul (hf : DifferentiableAt ℝ f v) (hφ : DifferentiableAt ℝ φ v) :
    ‖fderiv ℝ (fun x => f x • φ x) v‖ ≤ |f v| * ‖fderiv ℝ φ v‖ + ‖fderiv ℝ f v‖*‖φ v‖ := by
  rw [(hf.hasFDerivAt.fun_smul hφ.hasFDerivAt).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ φ v).le_opNorm x) (abs_nonneg _)
  rw [norm_smul,mul_right_comm ‖fderiv ℝ f v‖]
  exact mul_le_mul_of_nonneg_right ((fderiv ℝ f v).le_opNorm x) (norm_nonneg _)

theorem slope_abs (hB : 0 ≤ B) (R : ℝ) (x : Velocity) :
    |slope B R x| = 2*B + R^2*damp R x := by
  have := damp_pos R x
  rw [slope,abs_neg,abs_of_nonneg (by positivity)]

theorem score_norm (hB : 0 ≤ B) (hr : 0 ≤ R) (x : Velocity) :
    ‖scoreForm B R x‖ ≤ 2*B*‖x‖ + R := by
  rw [scoreForm,norm_smul,Real.norm_eq_abs,slope_abs hB,innerSL_apply_norm]
  linarith only [mul_le_mul_of_nonneg_left (damp_size R x) hr]

theorem slope_deriv (B R : ℝ) (x : Velocity) :
    HasFDerivAt (slope B R) ((R^4*damp R x^3) • innerSL ℝ x) x := by
  have h := (((damp_deriv R x).const_mul (R^2)).const_add (2*B)).neg
  convert h using 1
  ext y
  simp
  ring

theorem score_deriv_norm (hB : 0 ≤ B) (R : ℝ) (x : Velocity) :
    ‖fderiv ℝ (scoreForm B R) x‖ ≤ 2*B+2*R^2 := by
  refine (derivative_smul (slope_deriv B R x).differentiableAt
    (innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ).differentiableAt).trans ?_
  have hL : ‖(innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ one_pos.le ?_
    intro y
    rw [one_mul,innerSL_apply_norm]
  have hx := damp_pos R x
  rw [ContinuousLinearMap.fderiv,(slope_deriv B R x).fderiv,norm_smul,innerSL_apply_norm,
    Real.norm_of_nonneg (by positivity : 0 ≤ R^4*damp R x^3),slope_abs hB]
  have h₁ : (2*B+R^2*damp R x)*‖(innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ)‖ ≤ 2*B+R^2 :=
    (mul_le_of_le_one_right (by positivity) hL).trans
      (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) (damp_le R x)))
  have h₂ : (damp R x*(R*‖x‖))^2 ≤ 1 := by
    have he : (R*‖x‖)^2 ≤ root R x ^ 2 := by
      rw [root,sq_sqrt (by positivity),mul_pow]
      linarith
    rw [damp,mul_pow,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos (root_pos _ _)),mul_one]
    exact he
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ R^2*damp R x by positivity),
    mul_le_mul_of_nonneg_left (damp_le R x) (sq_nonneg R)]

end Packets

end FengWangKac.Boltzmann
