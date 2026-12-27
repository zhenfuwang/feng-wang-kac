import FengWangKac.BoltzmannRadialLaw

/-! # Random radii and uniform orthogonal frames -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

abbrev Spin := ℝ × Frame

def spinLaw (γ : ℝ) := (radialLaw γ).prod uniformFrame

instance spinLaw_sFinite (γ : ℝ) : SFinite (spinLaw γ) := by
  unfold spinLaw
  infer_instance

theorem spinLaw_pos (γ : ℝ) : ∀ᵐ x ∂spinLaw γ, 0 < x.1 :=
  Measure.quasiMeasurePreserving_fst.ae (radialLaw_pos γ)

def spoke (x : Spin) (s : ℝ) : Velocity := x.1 • frameMap x.2 (circle s)

theorem spoke_continuous : Continuous (Function.uncurry spoke) :=
  (continuous_fst.comp continuous_fst).smul (frame_apply_continuous.comp
    ((continuous_snd.comp continuous_fst).prodMk (circle_continuous.comp continuous_snd)))

theorem spoke_norm (x : Spin) (s : ℝ) : ‖spoke x s‖ = |x.1| := by
  rw [spoke,norm_smul,LinearIsometryEquiv.norm_map,circle_norm,mul_one,Real.norm_eq_abs]

theorem spoke_zero (r : ℝ) (U : Frame) :
    spoke (r,U) 0 = r • (rotate U pole : Velocity) := by
  rw [spoke,circle_zero]
  rfl

def powerLaw (γ : ℝ) : Measure Velocity :=
  volume.withDensity (fun z => ENNReal.ofReal (‖z‖ ^ γ))

instance (γ : ℝ) : SigmaFinite (powerLaw γ) := by unfold powerLaw; infer_instance

theorem powerLaw_lintegral (γ : ℝ) {F : Velocity → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂powerLaw γ) =
      ∫⁻ r : Radius, ENNReal.ofReal ((r : ℝ)^γ) *
        (∫⁻ e : Direction, F ((r : ℝ) • (e : Velocity)) ∂surface) ∂radial := by
  have hm : Measurable (fun z : Velocity => ENNReal.ofReal (‖z‖ ^ γ)) := by fun_prop
  have hp := polar_preserving.comp Measure.measurePreserving_swap
  rw [powerLaw,lintegral_withDensity_eq_lintegral_mul _ hm hF]
  simp only [Pi.mul_apply]
  rw [← hp.lintegral_comp (hm.mul hF)]
  refine (lintegral_prod _ ((hm.mul hF).comp hp.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun r => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun e => ?_
  change ENNReal.ofReal (‖(r:ℝ) • (e:Velocity)‖ ^ γ) * _ = _
  rw [norm_smul,unit_norm,mul_one,Real.norm_of_nonneg r.property.le]
  rfl

theorem spinLaw_lintegral (γ s : ℝ) {F : Velocity → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F (spoke x s) ∂spinLaw γ) = ∫⁻ z, F z ∂powerLaw γ := by
  have hm : Measurable (fun x : Spin => F (spoke x s)) :=
    hF.comp (spoke_continuous.measurable.comp (measurable_id.prodMk measurable_const))
  rw [spinLaw,lintegral_prod _ hm.aemeasurable,radialLaw_polar γ hm.lintegral_prod_right',
    powerLaw_lintegral γ hF,← lintegral_const_mul' _ _ (measure_ne_top surface _)]
  refine lintegral_congr fun r => ?_
  have he : Measurable (fun e : Direction => F ((r : ℝ) • (e : Velocity))) :=
    hF.comp (measurable_const.smul measurable_subtype_coe)
  rw [surface_frame he (meridian s),mul_left_comm]
  rfl

theorem spinLaw_preserving (γ s : ℝ) :
    MeasurePreserving (fun x => spoke x s) (spinLaw γ) (powerLaw γ) := by
  have hm : Measurable (fun x => spoke x s) :=
    spoke_continuous.measurable.comp (measurable_id.prodMk measurable_const)
  refine ⟨hm,Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm,spinLaw_lintegral γ s hF]

end FengWangKac.Boltzmann
