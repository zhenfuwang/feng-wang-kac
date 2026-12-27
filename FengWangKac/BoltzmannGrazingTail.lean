import FengWangKac.BoltzmannAngularTilt

/-! # A uniform bound on the ratio of angular tail to density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

theorem grazing_power_integral (hν : 0 < ν) (hε : 0 < ε) (hs : s ∈ Ioc 0 θ) :
    (∫ t in Ioc s θ, (t+ε)^(-1-ν)) ≤ (s+ε)^(-ν)/ν := by
  have hp := add_pos hs.1 hε
  have he : (∫ t in Ioc s θ, (t+ε)^(-1-ν)) =
      ∫ t in Ioc (s+ε) (θ+ε), t^(-1-ν) := by
    rw [← intervalIntegral.integral_of_le hs.2,
      ← intervalIntegral.integral_of_le (show s+ε ≤ θ+ε by linarith [hs.2])]
    exact intervalIntegral.integral_comp_add_right (fun t => t^(-1-ν)) ε
  have hlt : -1-ν < -1 := by linarith
  rw [he]
  have h := setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt hlt hp)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (hp.trans ht).le _)
    (Eventually.of_forall (show Ioc (s+ε) (θ+ε) ⊆ Ioi (s+ε) from Ioc_subset_Ioi_self))
  refine h.trans_eq ?_
  rw [integral_Ioi_rpow_of_lt hlt hp,show -1-ν+1 = -ν by ring,neg_div_neg_eq]

namespace PowerAngles

theorem density_integrable (h : PowerAngles b β ν θ c C) (hε : 0 < ε) :
    IntegrableOn (grazingDensity β ν θ ε) (Ioc 0 θ) := by
  have hi := integrableOn_add_rpow_Ioi_of_lt
    (show -1-ν < -1 by linarith [h.exponent.1]) (show -ε < 0 by linarith)
  refine ((hi.mono_set (Ioc_subset_Ioi_self (a := (0:ℝ)) (b := θ))).const_mul C).mono'
    (h.density_measurable ε).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (Real.norm_of_nonneg (h.density_pos hε hs).le).trans_le (h.density_bounds hε hs).2

theorem tail_integral (h : PowerAngles b β ν θ c C) (hε : 0 < ε) (hs : s ∈ Ioc 0 θ) :
    (∫ t in Ioc s θ, grazingDensity β ν θ ε t) ≤
      C / (ν*c) * (s+ε) * grazingDensity β ν θ ε s := by
  have hv := h.exponent.1
  have hc := h.lower_pos
  have hC := h.upper_pos
  have hp := add_pos hs.1 hε
  have hm : Ioc s θ ⊆ Ioc 0 θ := Ioc_subset_Ioc_left hs.1.le
  have hi := (h.density_integrable hε).mono_set hm
  have hj := (integrableOn_add_rpow_Ioi_of_lt (show -1-ν < -1 by linarith)
    (show -ε < s by linarith)).mono_set (Ioc_subset_Ioi_self (b := θ))
  refine (integral_mono_ae hi (hj.const_mul C)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => (h.density_bounds hε (hm ht)).2)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (grazing_power_integral hv hε hs) hC.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.density_bounds hε hs).1 (by positivity))
  rw [show (s+ε)^(-ν) = (s+ε)^(-1-ν)*(s+ε) by
    rw [← Real.rpow_add_one hp.ne',show -1-ν+1 = -ν by ring]]
  exact le_of_eq (by field_simp)

theorem tail_mass (h : PowerAngles b β ν θ c C) (hε : 0 < ε) (hs : s ∈ Ioc 0 θ) :
    (regularAngles b ν θ ε).real (Ioc s θ) ≤
      C / (ν*c) * (s+ε) * grazingDensity β ν θ ε s := by
  have hm : Ioc s θ ⊆ Ioc 0 θ := Ioc_subset_Ioc_left hs.1.le
  refine le_trans (le_of_eq ?_) (h.tail_integral hε hs)
  have he : (regularAngles b ν θ ε).restrict (Ioc 0 θ) (Ioc s θ) =
      regularAngles b ν θ ε (Ioc s θ) := by
    rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hm]
  rw [Measure.real,← he,h.regular_restrict hε,
    withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict_of_subset hm,
    ← ofReal_integral_eq_lintegral_ofReal ((h.density_integrable hε).mono_set hm)
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => (h.density_pos hε (hm ht)).le)]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => (h.density_pos hε (hm ht)).le))

end PowerAngles

end FengWangKac.Boltzmann
