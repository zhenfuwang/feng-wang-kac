import FengWangKac.BoltzmannFrameSurface

/-! # Power weighted radii and the exact cost of radial dilation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

def radialLaw (γ : ℝ) : Measure ℝ := surface univ •
  (volume.restrict (Ioi 0)).withDensity (fun r : ℝ => ENNReal.ofReal (r ^ (γ+2)))

instance (γ : ℝ) : SFinite (radialLaw γ) := by
  unfold radialLaw
  infer_instance

theorem radialLaw_pos (γ : ℝ) : ∀ᵐ r ∂radialLaw γ, 0 < r := by
  unfold radialLaw
  apply Measure.ae_smul_measure
  exact (ae_restrict_mem measurableSet_Ioi).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

theorem radialLaw_polar (γ : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, F r ∂radialLaw γ) = surface univ *
      ∫⁻ r : Radius, ENNReal.ofReal ((r : ℝ) ^ γ) * F r ∂radial := by
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (γ+2))) := by fun_prop
  have hr : Measurable (fun r : Radius => ENNReal.ofReal ((r : ℝ) ^ 2)) := by fun_prop
  rw [radialLaw,lintegral_smul_measure,smul_eq_mul,lintegral_withDensity_eq_lintegral_mul _ hm hF,
    radial,Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _ hr (by fun_prop),
    ← lintegral_subtype_comap measurableSet_Ioi]
  refine congrArg (surface univ * ·) (lintegral_congr fun r => ?_)
  have hp : 0 < (r : ℝ) := r.property
  simp only [Pi.mul_apply,Real.rpow_add hp,Real.rpow_two,
    ENNReal.ofReal_mul (Real.rpow_nonneg hp.le γ)]
  ac_rfl

theorem scale_ray (hc : 0 < c) :
    (volume.restrict (Ioi 0)).map (fun r : ℝ => c*r) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ioi (0:ℝ)) := by
  have he : (fun r : ℝ => c*r) ⁻¹' Ioi (0:ℝ) = Ioi 0 := by
    ext r
    exact mul_pos_iff_of_pos_left hc
  have h : (volume : Measure ℝ).map (fun r => c*r) = ENNReal.ofReal c⁻¹ • volume := by
    simpa only [smul_eq_mul,Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hc)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
  have hr := Measure.restrict_map (μ := (volume : Measure ℝ))
    (show Measurable (fun r : ℝ => c*r) by fun_prop) (measurableSet_Ioi (a := 0))
  rw [he,h,Measure.restrict_smul] at hr
  exact hr.symm

theorem scale_power (hc : 0 < c) (hr : 0 < r) (γ : ℝ) :
    r ^ (γ + 2) = (c⁻¹) ^ (γ + 2) * (c*r) ^ (γ + 2) := by
  rw [← Real.mul_rpow (inv_pos.mpr hc).le (mul_pos hc hr).le,inv_mul_cancel_left₀ hc.ne']

theorem radialLaw_scale (hc : 0 < c) (γ : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, F (c*r) ∂radialLaw γ) =
      ENNReal.ofReal (c ^ (-3-γ)) * ∫⁻ R, F R ∂radialLaw γ := by
  let G (R : ℝ) := ENNReal.ofReal (R ^ (γ+2)) * F R
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (γ+2))) := by fun_prop
  have hG : Measurable G := hm.mul hF
  have hm' : Measurable (fun r : ℝ => c*r) := by fun_prop
  have hs : (∫⁻ r in Ioi (0:ℝ), G (c*r)) = ENNReal.ofReal c⁻¹ * ∫⁻ R in Ioi (0:ℝ), G R := by
    rw [← lintegral_map hG hm',scale_ray hc,lintegral_smul_measure,smul_eq_mul]
  have hid : (c⁻¹) ^ (γ+2) * c⁻¹ = c ^ (-3-γ) := by
    rw [← Real.rpow_add_one (inv_pos.mpr hc).ne',Real.inv_rpow hc.le,← Real.rpow_neg hc.le]
    ring_nf
  simp only [radialLaw,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hm hF,
    lintegral_withDensity_eq_lintegral_mul _ hm (show Measurable (fun r => F (c*r)) from hF.comp hm'),
    Pi.mul_apply]
  have hx : (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ (γ+2)) * F (c*r)) =
      ENNReal.ofReal ((c⁻¹) ^ (γ+2)) * (∫⁻ r in Ioi (0:ℝ), G (c*r)) := by
    rw [← lintegral_const_mul _ (show Measurable (fun r => G (c*r)) from hG.comp hm')]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [scale_power hc hr,ENNReal.ofReal_mul (by positivity),mul_assoc]
  rw [hx,hs,← hid,ENNReal.ofReal_mul (by positivity)]
  unfold G
  ac_rfl

end FengWangKac.Boltzmann
