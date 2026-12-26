import FengWangKac.LandauBilinear
import FengWangKac.HessianFluxBound
import FengWangKac.SpatialProfile

/-!
# The physical flux before the logarithmic gradient estimate

Expand each coordinate against the convolution matrix. Signed weights
carry the score inside the integral, and polarization supplies continuous
differentiability even for those weights.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac

variable {f : Velocity → ℝ} {H K a : ℝ}

theorem coulomb_basis (e : OrthonormalBasis (Fin 3) ℝ Velocity) (z p q : Velocity) :
    ⟪p,coulomb z q⟫_ℝ = ∑ i, ⟪q,e i⟫_ℝ * ⟪p,coulomb z (e i)⟫_ℝ := by
  simp only [coulomb_symmetric z p, real_inner_comm _ (coulomb z p)]
  exact (e.sum_inner_mul_inner q (coulomb z p)).symm

namespace LogCurvature

theorem meanFlux_component (h : LogCurvature f H) (hw : FluxWeight f K a)
    (e : OrthonormalBasis (Fin 3) ℝ Velocity) (v p : Velocity) :
    ⟪p,meanFlux f v⟫_ℝ =
      ∑ i, (⟪logGradient f v,e i⟫_ℝ * landauBilinear f v p (e i) -
        landauBilinear (fun w => ⟪logGradient f w,e i⟫_ℝ * f w) v p (e i)) := by
  let S (i : Fin 3) (w : Velocity) :=
    ⟪logGradient f v,e i⟫_ℝ * (⟪p,coulomb (v-w) (e i)⟫_ℝ * f w) -
      ⟪p,coulomb (v-w) (e i)⟫_ℝ * (⟪logGradient f w,e i⟫_ℝ * f w)
  have hs (i : Fin 3) : Integrable (S i) ∧
      (∫ w, S i w) = ⟪logGradient f v,e i⟫_ℝ * landauBilinear f v p (e i) -
        landauBilinear (fun w => ⟪logGradient f w,e i⟫_ℝ * f w) v p (e i) := by
    obtain ⟨_,_,hw'⟩ := h.score_weight hw (e i)
    have i₁ := (hw.bilinear_integrable v p (e i)).const_mul ⟪logGradient f v,e i⟫_ℝ
    have i₂ := hw'.bilinear_integrable v p (e i)
    refine ⟨i₁.sub i₂, ?_⟩
    unfold S landauBilinear
    rw [integral_sub i₁ i₂, integral_const_mul]
  have hi : ⟪p,meanFlux f v⟫_ℝ = ∫ w, ⟪p,f w • collisionFlux f v w⟫_ℝ :=
    ((innerSL ℝ p).integral_comp_comm (h.pair_integrable hw v)).symm
  have he (w : Velocity) : ⟪p,f w • collisionFlux f v w⟫_ℝ = ∑ i, S i w := by
    rw [real_inner_smul_right, collisionFlux, coulomb_basis e, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sub_left]
    unfold S
    ring
  simp_rw [hi, he]
  rw [integral_finset_sum _ (fun i _ => (hs i).1)]
  exact sum_congr rfl fun i _ => (hs i).2

theorem mean_contDiff (h : LogCurvature f H) (hw : FluxWeight f K a)
    (hd : ContDiff ℝ 1 (logGradient f)) : ContDiff ℝ 1 (meanFlux f) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hs (p : Velocity) : ContDiff ℝ 1 (fun v => ⟪p,meanFlux f v⟫_ℝ) := by
    simp only [h.meanFlux_component hw e]
    apply ContDiff.sum
    intro i _
    obtain ⟨_,_,hw'⟩ := h.score_weight hw (e i)
    exact ((hd.inner ℝ contDiff_const).mul (hw.bilinear_contDiff p (e i))).sub
      (hw'.bilinear_contDiff p (e i))
  have he : meanFlux f = fun v => ∑ i, ⟪e i,meanFlux f v⟫_ℝ • e i := by
    funext v
    exact (e.sum_repr' _).symm
  rw [he]
  exact ContDiff.sum fun i _ => (hs (e i)).smul contDiff_const

theorem mass_contDiff (h : LogCurvature f H) (hw : FluxWeight f K a)
    (hp : ∀ v, 0 < f v) (hs : ContDiff ℝ (1+1) f) :
    ContDiff ℝ 1 (landauMassFlux f) :=
  (hs.of_le (by simp)).smul (h.mean_contDiff hw (contDiff_logGradient hp hs))

end LogCurvature
end FengWangKac
