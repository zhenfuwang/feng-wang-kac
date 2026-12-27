import FengWangKac.SharpDualCompensator

/-! # Smooth test directions on the active sample -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.DualFlux.Split

variable {N n m : ℕ} (e : Split N n m) {ε G H : ℝ} {f : Velocity → ℝ}

def direction (ε : ℝ) (z : AffineMode) (j : Fin m) (V : Configuration N) :=
  weight (V (right e j)) • affine (V (right e j)) (regInv ε (active e V) z)

theorem direction_smooth (hε : 0 < ε) (z : AffineMode) (j : Fin m) :
    ContDiff ℝ 1 (direction e ε z j) := by
  have hu : ContDiff ℝ 1 (active e) := (active_smooth e).of_le (by simp)
  have hv : ContDiff ℝ 1 (fun V : Configuration N => V (right e j)) :=
    contDiff_apply ℝ Velocity _
  exact (contDiff_weight.comp hv).smul ((contDiff_affine.comp hv).clm_apply
    (((contDiff_regInv hε).comp hu).clm_apply contDiff_const))

theorem direction_div (ε : ℝ) (z : AffineMode) (j : Fin m) (V : Configuration N) :
    particleDivergence (direction e ε z j) (right e j) V =
    velocityDivergence (modeField (fun w => regInv ε (Function.update (active e V) j w) z))
      (active e V j) := by
  simp only [particleDivergence,particleGradient,direction,Function.update_self,active_update,
    velocityDivergence,modeField]
  rfl

theorem direction_size (V : Configuration N) (z : AffineMode) (j : Fin m) :
    bracket (V (right e j)) * ‖direction e ε z j V‖ ≤ ‖regInv ε (active e V) z‖ := by
  let v := V (right e j)
  let u := regInv ε (active e V) z
  have hb := bracket_pos v
  change bracket v * ‖weight v • affine v u‖ ≤ ‖u‖
  rw [norm_smul,Real.norm_of_nonneg (weight_pos _).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (affine_le v u) (weight_pos _).le) hb.le).trans ?_
  rw [weight]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (bracket_ge_one v) (norm_nonneg u)]

theorem direction_reg (hε : 0 < ε) (V : Configuration N) (z : AffineMode) (j : Fin m) :
    bracket (V (right e j)) * ‖direction e ε z j V‖ ≤ ε⁻¹ * ‖z‖ := by
  have he := ell_nonneg (active e V)
  have hi := (norm_regInv (add_pos_of_pos_of_nonneg hε he)).trans
    (inv_anti₀ hε (le_add_of_nonneg_right he))
  exact (direction_size e V z j).trans (((regInv ε (active e V)).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))

theorem direction_div_bound (hε : 0 < ε) (h : FluxBounds f G H)
    (V : Configuration N) (z : AffineMode) (j : Fin m) :
    |particleDivergence (direction e ε z j) (right e j) V| ≤
    20 / m * (ε⁻¹)^2 * ‖z‖ + (9+2*G) * (ε⁻¹ * ‖z‖) + G * (ε⁻¹ * ‖z‖) := by
  let W := active e V
  have he := ell_nonneg W
  have hi := inv_anti₀ hε (le_add_of_nonneg_right he)
  have hp := add_pos_of_pos_of_nonneg hε he
  have hl := regInv_divergence_error f W j hp z
  dsimp only at hl
  simp only [show modeField (fun w => regInv ε (Function.update W j w) z) (W j) =
    direction e ε z j V by rw [modeField,Function.update_eq_self]; rfl] at hl
  have hh := (abs_real_inner_le_norm (weightedDiv f (W j)) (regInv ε W z)).trans
    (mul_le_mul (norm_weightedDiv h _) (((regInv ε W).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((norm_regInv hp).trans hi) (norm_nonneg _))) (norm_nonneg _)
        (by linarith [h.gradient_nonneg]))
  have hx := (abs_real_inner_le_norm (direction e ε z j V) (logGradient f (W j))).trans
    (mul_le_mul_of_nonneg_left (h.gradient (W j)) (norm_nonneg _))
  have ht : |⟪direction e ε z j V,logGradient f (W j)⟫_ℝ| ≤ G * (ε⁻¹ * ‖z‖) :=
    hx.trans ((show _ = G * (bracket (W j) * ‖direction e ε z j V‖) by ring).trans_le
      (mul_le_mul_of_nonneg_left (direction_reg e hε V z j) h.gradient_nonneg))
  have hd := hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hi 2) (by positivity)) (norm_nonneg _))
  rw [direction_div]
  unfold W at hd hh ht
  rw [abs_le] at hd hh ht ⊢
  constructor <;> linarith only [hd,hh,ht]

end FengWangKac.Sharp.DualFlux.Split
