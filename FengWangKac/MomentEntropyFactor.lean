import FengWangKac.MomentGrowthTime
import FengWangKac.LocalLandauEntropy

/-!
# An entropy integrating factor for moments

An error proportional to the cutoff scale is added to each truncated
moment before multiplication by exp(C H). This compensates for the
untruncated moment multiplying the dissipation in the differential
estimate. The error vanishes at both endpoints.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.MomentGrowth

theorem relative_nonneg {f : Velocity → ℝ} (hf : PositiveDensity f)
    (hi : Integrable (fun v => f v * log (f v / maxwellian v))) :
    0 ≤ velocityEntropy f maxwellian := by
  have integrable_maxwellian : Integrable maxwellian :=
    Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)
  have he := integral_mono (hf.integrable.sub' integrable_maxwellian) hi
  rw [integral_sub hf.integrable integrable_maxwellian,hf.mass,integral_maxwellian,sub_self] at he
  refine he fun v => ?_
  have hp := hf.pos v
  have h := log_le_sub_one_of_pos (div_pos (maxwellian_pos v) hp)
  rw [← inv_div,log_inv] at h
  field_simp at h
  linarith only [h]

theorem entropy_factor {M : ℝ → ℝ → ℝ} {H D : ℝ → ℝ} {T A B C E : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hc : ContinuousOn (Function.uncurry M) (Icc 0 T ×ˢ univ))
    (hH : ContinuousOn H (Ici 0)) (hh : ∀ t, 0 ≤ t → 0 ≤ H t)
    (hd : ∀ t, 0 < t → HasDerivAt H (-D t) t) (hp : ∀ t, 0 < t → 0 ≤ D t)
    (hm : 0 ≤ M T 0)
    (he : ∀ r, 0 < r → r ≤ 1 → ∀ t ∈ Ioo 0 T, M t 0 ≤ M t r + E * r ∧
      ∃ d, HasDerivAt (fun s => M s r) d t ∧ d ≤ A + B * r + C * M t 0 * D t) :
    M T 0 ≤ exp (C * H 0) * (M 0 0 + A * T) := by
  let F := fun t r => exp (C * H t) * (M t r + E * r)
  have hh' : AntitoneOn H (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -D t) (convex_Ici _) hH
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact neg_nonpos.mpr (hp t ht)
  have hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) := by
    have h₁ : ContinuousOn (fun z : ℝ × ℝ => H z.1) (Icc 0 T ×ˢ univ) :=
      hH.comp continuous_fst.continuousOn fun _ hz => hz.1.1
    exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h₁)).mul (hc.add (continuousOn_const.mul continuous_snd.continuousOn))
  have hu := truncated_linear_bound (M := F) (C := exp (C * H 0) * A)
    (B := exp (C * H 0) * B) hF hT
  have hle : M T 0 ≤ F T 0 := by
    simp only [F,mul_zero,add_zero]
    exact le_mul_of_one_le_left hm (one_le_exp_iff.mpr (mul_nonneg hC (hh T hT.le)))
  refine hle.trans ((hu ?_).trans_eq (by unfold F; ring))
  intro r hr hr' t ht
  obtain ⟨h₀,d,h₁,h₂⟩ := he r hr hr' t ht
  refine ⟨_,(((hd t ht.1).const_mul C).exp).mul (h₁.add_const (E*r)),?_⟩
  have hx := mul_le_mul_of_nonneg_left h₀ (mul_nonneg hC (hp t ht.1))
  have hy := exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (hh' left_mem_Ici ht.1.le ht.1.le) hC)
  have hz := mul_le_mul_of_nonneg_right hy (show 0 ≤ A+B*r by positivity)
  have h₃ : d + C * (-D t) * (M t r + E*r) ≤ A + B*r := by linarith only [hx,h₂]
  linarith only [hz,mul_le_mul_of_nonneg_left h₃ (exp_pos (C*H t)).le]

end FengWangKac.MomentGrowth
