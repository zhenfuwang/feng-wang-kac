import FengWangKac.BoltzmannFrameSurface

/-! # The angular marginal including the singular kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

def angleMeasure (b : Angular) : Measure ℝ :=
  angleSurface.withDensity (fun θ => ENNReal.ofReal (b (cos θ)))

instance (b : Angular) : SigmaFinite (angleMeasure b) := by
  unfold angleMeasure
  infer_instance

theorem angleMeasure_lintegral (b : Angular) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ s, F s ∂angleMeasure b) =
      ∫⁻ σ, ENNReal.ofReal (b (dot pole σ)) * F (arccos (dot pole σ)) ∂surface := by
  have hm : Measurable (fun θ => ENNReal.ofReal (b (cos θ))) :=
    (b.measurable.comp measurable_cos).ennreal_ofReal
  have ha : Measurable (fun σ => arccos (dot pole σ)) := measurable_arccos.comp (measurable_dot pole)
  rw [angleMeasure,lintegral_withDensity_eq_lintegral_mul _ hm hF,angleSurface]
  simp only [Pi.mul_apply]
  rw [lintegral_map (hm.mul hF) ha]
  refine lintegral_congr fun σ => ?_
  simp only [Real.cos_arccos (abs_le.mp (abs_dot pole σ)).1 (abs_le.mp (abs_dot pole σ)).2]

theorem angleMeasure_range (hb : b.Folded) : ∀ᵐ s ∂angleMeasure b, s ∈ Ioc 0 (π/2) := by
  rw [angleMeasure,ae_withDensity_iff (show Measurable (fun θ => ENNReal.ofReal (b (cos θ)))
    from (b.measurable.comp measurable_cos).ennreal_ofReal)]
  have ha : Measurable (fun σ => arccos (dot pole σ)) := measurable_arccos.comp (measurable_dot pole)
  apply ae_map_iff ha.aemeasurable _ |>.2
  · filter_upwards with σ h
    rw [Real.cos_arccos (abs_le.mp (abs_dot pole σ)).1 (abs_le.mp (abs_dot pole σ)).2] at h
    have h' := hb _ (show b (dot pole σ) ≠ 0 from fun e => h (by rw [e,ENNReal.ofReal_zero]))
    exact ⟨Real.arccos_pos.mpr h'.2,Real.arccos_le_pi_div_two.mpr h'.1⟩
  · simp only [imp_iff_not_or,ne_eq,not_not,setOf_or]
    exact ((b.measurable.comp measurable_cos).ennreal_ofReal
      (measurableSet_singleton 0)).union measurableSet_Ioc

theorem angleMeasure_second (b : Angular) :
    (∫⁻ s, ENNReal.ofReal (sin s ^ 2) ∂angleMeasure b) = ENNReal.ofReal b.betaTwo := by
  rw [angleMeasure_lintegral b (by fun_prop),Angular.betaTwo,
    ofReal_integral_eq_lintegral_ofReal (b.second_integrable pole)
      (ae_of_all _ (b.second_nonneg pole))]
  refine lintegral_congr fun σ => ?_
  rw [Real.sin_sq,Real.cos_arccos (abs_le.mp (abs_dot pole σ)).1
    (abs_le.mp (abs_dot pole σ)).2,secondWeight,mul_comm _ (b _),ENNReal.ofReal_mul (b.nonneg _)]

theorem angleMeasure_mass (hb : b.Cutoff) :
    angleMeasure b univ = ENNReal.ofReal b.mass := by
  have h := angleMeasure_lintegral b (F := fun _ => 1) measurable_const
  simpa [Angular.mass,ofReal_integral_eq_lintegral_ofReal hb
    (ae_of_all _ (fun σ => b.nonneg (dot pole σ)))] using h

theorem Angular.Cutoff.angleFinite (hb : b.Cutoff) : IsFiniteMeasure (angleMeasure b) :=
  ⟨by rw [angleMeasure_mass hb]; exact ENNReal.ofReal_lt_top⟩

theorem weighted_surface_pair (b : Angular) {F : Direction × Direction → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, ENNReal.ofReal (b (dot x.1 x.2)) * F x ∂surface.prod surface) =
      surface univ * ∫⁻ s, ∫⁻ U, F (scatterPair s U) ∂uniformFrame ∂angleMeasure b := by
  have hm : Measurable (fun θ => ENNReal.ofReal (b (cos θ))) :=
    (b.measurable.comp measurable_cos).ennreal_ofReal
  have hd : Measurable (fun x : Direction × Direction => dot x.1 x.2) :=
    ((continuous_subtype_val.comp continuous_fst).inner (𝕜 := ℝ)
      (continuous_subtype_val.comp continuous_snd)).measurable
  have hG : Measurable (fun s => ∫⁻ U, F (scatterPair s U) ∂uniformFrame) :=
    (hF.comp measurable_scatterPair).lintegral_prod_right'
  rw [surface_pair (show Measurable (fun x : Direction × Direction =>
    ENNReal.ofReal (b (dot x.1 x.2)) * F x) from (b.measurable.comp hd).ennreal_ofReal.mul hF),
    angleMeasure,lintegral_withDensity_eq_lintegral_mul _ hm hG]
  refine congrArg (surface univ * ·) (lintegral_congr fun s => ?_)
  simp only [scatter_cosine]
  exact lintegral_const_mul _ (hF.comp (measurable_scatterPair.comp
    (measurable_const.prodMk measurable_id)))

end FengWangKac.Boltzmann
