import FengWangKac.BoltzmannHSLzRestricted

/-! # Disintegration of cap averages and comparison with dissipation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


variable {G : Directions → ℝ} {H : Direction → ℝ}

def window (r : ℝ) (G : Directions → ℝ) :=
  {p : Directions | ‖(p.1:Velocity)-(p.2:Velocity)‖ ≤ r}.indicator
    (fun p => ENNReal.ofReal (G p))

theorem window_meas (hG : Measurable G) (r : ℝ) : Measurable (window r G) :=
  hG.ennreal_ofReal.indicator (measurableSet_le (by fun_prop) measurable_const)

theorem window_left (r : ℝ) (G : Directions → ℝ) (d : Direction) :
    (∫⁻ e, window r G (e,d) ∂surface) = onCap r G d := by
  rw [onCap,← lintegral_indicator (HSL.cap_meas d r)]
  refine lintegral_congr fun e => ?_
  by_cases he : e ∈ HSL.cap d r
  · exact (indicator_of_mem (show (e,d) ∈ {p : Directions |
      ‖(p.1:Velocity)-(p.2:Velocity)‖ ≤ r} from he) _).trans (indicator_of_mem he
        (fun e => ENNReal.ofReal (G (e,d)))).symm
  exact (indicator_of_notMem (show (e,d) ∉ {p : Directions |
    ‖(p.1:Velocity)-(p.2:Velocity)‖ ≤ r} from he) _).trans (indicator_of_notMem he _).symm

theorem onCap_meas (hG : Measurable G) (r : ℝ) : Measurable (onCap r G) := by
  rw [← funext (window_left r G)]
  exact (window_meas hG r).lintegral_prod_left'

theorem onCap_integral (hG : Measurable G) (r : ℝ) :
    (∫⁻ d, onCap r G d ∂surface) =
      ∫⁻ e, ∫⁻ d, window r G (e,d) ∂surface ∂surface := by
  rw [← funext (window_left r G),← lintegral_prod_symm' _ (window_meas hG r),
    lintegral_prod _ (window_meas hG r).aemeasurable]

theorem area_integral (hH : Measurable H) (r : ℝ) :
    (∫⁻ d, onCap r (lift H) d ∂surface) =
      ∫⁻ e, surface (HSL.cap (e:Velocity) r) * ENNReal.ofReal (H e) ∂surface := by
  rw [onCap_integral (lift_meas hH)]
  refine lintegral_congr fun e => ?_
  rw [mul_comm,← setLIntegral_const,← lintegral_indicator (HSL.cap_meas e r)]
  refine lintegral_congr fun d => ?_
  have he : (e,d) ∈ {p : Directions | ‖(p.1:Velocity)-(p.2:Velocity)‖ ≤ r} ↔ d ∈ HSL.cap e r := by
    change ‖(e:Velocity)-(d:Velocity)‖ ≤ r ↔ ‖(d:Velocity)-(e:Velocity)‖ ≤ r
    rw [norm_sub_rev]
  by_cases hd : d ∈ HSL.cap e r
  · rw [window,indicator_of_mem (he.mpr hd),indicator_of_mem hd]
    rfl
  rw [window,indicator_of_notMem (mt he.mp hd),indicator_of_notMem hd]

theorem area_lower (hH : Measurable H) (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    ENNReal.ofReal (π/256 * δ^2) * (∫⁻ e, ENNReal.ofReal (H e) ∂surface) ≤
      ∫⁻ d, onCap (δ/2) (lift H) d ∂surface := by
  rw [area_integral hH,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => mul_le_mul_right' ?_ _
  have hh := (HSL.cap_area (unit_norm e) (half_pos hd.1) (by linarith [hd.2])).1
  rw [show π/256 * δ^2 = π/64 * (δ/2)^2 by ring]
  exact (ENNReal.ofReal_le_ofReal hh).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

theorem area_upper (hH : Measurable H) (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    (∫⁻ d, onCap δ (lift H) d ∂surface) ≤
      ENNReal.ofReal (12*π * δ^2) * ∫⁻ e, ENNReal.ofReal (H e) ∂surface := by
  rw [area_integral hH,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => mul_le_mul_right' ?_ _
  have hh := (HSL.cap_area (unit_norm e) hd.1 (by linarith [hd.2])).2
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hh)

theorem average_upper (hb : PowerAngles b β ν₀ (π/2) l D)
    (hG : Measurable G) (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    (∫⁻ d, onCap δ G d ∂surface) ≤
      ENNReal.ofReal (polarConstant l ν₀ * δ^2 * δ^ν₀) * Fisher.circle b G := by
  have hP := polarConstant_pos hb.lower_pos ν₀
  have hδ := hd.1
  have hd' : Measurable (fun p : Directions => dot p.1 p.2) := by unfold dot; fun_prop
  have hw := (b.measurable.comp hd').ennreal_ofReal.mul hG.ennreal_ofReal
  rw [onCap_integral hG,Fisher.circle,directions,
    lintegral_prod _ (show Measurable (fun p : Directions => ENNReal.ofReal
      (b (dot p.1 p.2)) * ENNReal.ofReal (G p)) from hw).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [cap_kernel hb hd e] with d hc
  by_cases he : (e,d) ∈ {p : Directions | ‖(p.1:Velocity)-(p.2:Velocity)‖ ≤ δ}
  · rw [window,indicator_of_mem he,← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ polarConstant l ν₀ * δ^2 * δ^ν₀)]
    exact le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal (hc he))
  rw [window,indicator_of_notMem he]
  exact zero_le _

end Fisher.LocalCap
end FengWangKac.Boltzmann
