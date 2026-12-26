import FengWangKac.WeightedContinuumMixedBasic

/-!
# Quadratic tests for the relative score

For a centered density, each second degree monomial integrates to zero
against each spatial derivative of the density. Only instantaneous
regularity and integrability are needed for this integration by parts.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.Continuum
variable {f : Velocity → ℝ} {p : Velocity → Velocity} {D : ℝ}

private theorem score_component (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (he : ∀ v, p v = logGradient f v + v)
    (v : Velocity) (k : Fin 3) :
    fderiv ℝ f v (EuclideanSpace.single k 1) = (p v k - v k) * f v := by
  have hi := EuclideanSpace.inner_single_right k (1 : ℝ) (gradient f v)
  rw [he,PiLp.add_apply,add_sub_cancel_right,mul_comm,← smul_eq_mul,
    ← PiLp.smul_apply,← gradient_eq_density_smul_logGradient hd hp]
  simpa only [gradient,toDual_symm_apply,star_trivial,one_mul] using hi

private theorem coordinate_bound (v : Velocity) (i : Fin 3) :
    ‖v i‖ ≤ bracket v := (PiLp.norm_apply_le _ _).trans (norm_le_bracket _)

private theorem pair_bound (v : Velocity) (i j : Fin 3) : ‖v i * v j‖ ≤ bracket v ^ 2 := by
  rw [norm_mul,sq]
  exact mul_le_mul (coordinate_bound _ _) (coordinate_bound _ _) (norm_nonneg _) (bracket_pos v).le

private theorem product_derivative (v d : Velocity) (i j : Fin 3) :
    fderiv ℝ (fun x : Velocity => x i * x j) v d = d i * v j + d j * v i := by
  have he := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := v))
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) * ⇑(EuclideanSpace.proj (𝕜 := ℝ) j)) v d = _
  rw [he.fderiv]
  simp
  ring

theorem Data.monomial_score (h : Data f p D) (hd : Differentiable ℝ f)
    (he : ∀ v, p v = logGradient f v + v) (hm : (∫ v, f v • v) = 0) (i j k : Fin 3) :
    Integrable (fun v => v i * v j * ((p v k - v k) * f v)) ∧
      (∫ v, v i * v j * ((p v k - v k) * f v)) = 0 := by
  let d : Velocity := EuclideanSpace.single k 1
  let g := fun v : Velocity => v i * v j
  have hc (l : Fin 3) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) l
  have hg : Differentiable ℝ g :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable
  have hv (l : Fin 3) : Integrable (fun v : Velocity => v l * f v) := by
    refine h.integrable_mul (by decide : 1 ≤ 4) (hc l) (M := 1) ?_
    simpa only [pow_one,one_mul] using fun v => coordinate_bound v l
  have hz (l : Fin 3) : (∫ v : Velocity, v l * f v) = 0 := by
    have hid := (EuclideanSpace.proj (𝕜 := ℝ) l).integral_comp_comm h.velocity_int
    rw [hm,map_zero] at hid
    simpa [mul_comm] using hid
  have hig : Integrable (fun v => g v * f v) := by
    refine h.integrable_mul (by decide : 2 ≤ 4) hg.continuous (M := 1) ?_
    simpa only [g,one_mul] using fun v => pair_bound v i j
  have hp : Integrable (fun v => v i * v j * ((p v k - v k) * f v)) := by
    simp_rw [← mul_assoc]
    refine h.integrable_mul (by decide : 3 ≤ 4)
      (hg.continuous.mul (((hc k).comp h.score).sub (hc k))) (M := D + 1) ?_
    intro v
    have hb := bracket_pos v
    have hb' : ‖p v k - v k‖ ≤ D * bracket v + bracket v :=
      (norm_sub_le _ _).trans (add_le_add
        ((PiLp.norm_apply_le _ _).trans (h.growth _)) (coordinate_bound _ _))
    rw [norm_mul]
    exact (mul_le_mul (pair_bound _ _ _) hb' (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hq : Integrable (fun v => fderiv ℝ g v d * f v) := by
    simp_rw [g,product_derivative,add_mul,mul_assoc]
    exact ((hv j).const_mul _).add ((hv i).const_mul _)
  have ha := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := g) (g := f) (v := EuclideanSpace.single k 1) (μ := volume) hq
    (by simp_rw [score_component hd h.pos he]; exact hp) hig hg hd
  refine ⟨hp,?_⟩
  rw [show (fun v => v i * v j * ((p v k - v k) * f v)) =
      (fun v => g v * fderiv ℝ f v d) by simp only [g,d,score_component hd h.pos he],ha]
  simp_rw [g,product_derivative,add_mul,mul_assoc]
  rw [integral_add ((hv j).const_mul _) ((hv i).const_mul _),
    integral_const_mul,integral_const_mul,hz,hz]
  ring

end FengWangKac.Continuum
