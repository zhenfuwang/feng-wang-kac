import FengWangKac.SharpSquareEigen

/-! # A centered Gaussian with variances 5/2, 1/4 and 1/4 -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}
open Lower InnerProductSpace
variable {A : Velocity →L[ℝ] Velocity} {a : ℝ}

def axis (i : Fin 3) : Velocity := EuclideanSpace.single i 1

@[simp] theorem norm_axis (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis]

def exponent : Velocity →L[ℝ] Velocity :=
  (-2:ℝ) • ContinuousLinearMap.id ℝ Velocity +
    (9/5:ℝ) • (innerSL ℝ (axis 0)).smulRight (axis 0)

def datum := normal exponent

def rate (i : Fin 3) : ℝ := if i = 0 then -1/5 else -2

theorem symmetric : Lower.Symmetric exponent := by
  intro v w
  simp only [exponent,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [show ⟪v,axis 0⟫_ℝ = ⟪axis 0,v⟫_ℝ from real_inner_comm _ _]
  ring

theorem negative : Negative exponent := by
  intro v hv
  have h := abs_real_inner_le_norm (axis 0) v
  rw [norm_axis,one_mul] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  simp only [quad,exponent,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  nlinarith only [hh,pow_pos (norm_pos_iff.mpr hv) 2]

theorem eigen (i : Fin 3) : exponent (axis i) = rate i • axis i := by
  simp only [exponent,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply]
  by_cases hi : i = 0
  · subst i
    rw [real_inner_self_eq_norm_sq,norm_axis]
    norm_num [rate]
    module
  simp [axis,EuclideanSpace.inner_single_left,hi,Ne.symm hi,rate]

theorem nonScalar : NonScalar exponent := by
  rintro ⟨c,hc⟩
  have he (i : Fin 3) : rate i = c := by
    have hn : axis i ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_axis]; norm_num)
    exact (smul_left_injective ℝ hn) ((eigen i).symm.trans (hc _))
  have hh := (he 0).trans (he 1).symm
  norm_num [rate] at hh

theorem variance (i : Fin 3) : directional datum (axis i) = (-2*rate i)⁻¹ :=
  negative.eigenvalue symmetric (eigen i) (norm_axis i) (by unfold rate; split <;> norm_num)

theorem high : 2 < directional datum (axis 0) := by rw [variance]; norm_num [rate]

theorem energy : (∫ v, ‖v‖ ^ 2 * datum v) = 3 := by
  have he (v : Velocity) : ‖v‖ ^ 2 * datum v =
      ∑ i, ⟪axis i,v⟫_ℝ ^ 2 * datum v := by
    rw [← Finset.sum_mul,← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
    simp [axis,EuclideanSpace.inner_single_left,dotProduct,sq]
  simp_rw [he]
  unfold datum
  rw [integral_finset_sum _ (fun i _ => negative.moment (axis i))]
  change (∑ i, directional datum (axis i)) = 3
  simp_rw [variance]
  norm_num [Fin.sum_univ_succ,rate]

theorem anisotropic : Anisotropic exponent datum := by
  refine ⟨symmetric,negative,nonScalar,⟨-log (partition exponent),fun v => ?_⟩,
    negative.density.mass,energy⟩
  rw [datum,normal,exp_add,exp_neg,exp_log negative.partition_pos,div_eq_mul_inv]

end FengWangKac.Sharp.Square
