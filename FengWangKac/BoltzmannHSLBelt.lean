import FengWangKac.BoltzmannHSLCap
import FengWangKac.BoltzmannPacketLatitude

/-! # Uniform area lower bounds for belts away from the poles -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


def belt (e : Direction) (c r : ℝ) := {σ : Direction | |dot e σ - c| ≤ r}

theorem belt_meas (e : Direction) (c r : ℝ) : MeasurableSet (belt e c r) :=
  measurableSet_le ((measurable_dot e).sub measurable_const).abs measurable_const

theorem belt_axis (e : Direction) (c r : ℝ) :
    surface.real (belt e c r) = surface.real (belt pole c r) := by
  rw [← integral_indicator_one (belt_meas e c r),← integral_indicator_one (belt_meas pole c r)]
  let b : ℝ → ℝ := {t | |t - c| ≤ r}.indicator 1
  have h (e σ : Direction) : (belt e c r).indicator (1 : Direction → ℝ) σ = b (dot e σ) := by
    simp [Set.indicator,belt,b]
  simp_rw [h]
  exact angular_integral b e pole

open Packets

private theorem latitude_length (hc : |c| ≤ 1/2) (ht : t ∈ Icc (0:ℝ) (1/4)) :
    ‖latitude c t‖ = 1 := by
  have hx : 0 ≤ 1 - c^2 - t^2 := by
    have hm := pow_le_pow_left₀ (abs_nonneg c) hc 2
    rw [sq_abs] at hm
    linarith only [hm,pow_le_pow_left₀ ht.1 ht.2 2]
  have he : ‖latitude c t‖^2 = 1 := by
    unfold latitude axis
    rw [norm_add_sq_real,norm_add_sq_real,inner_add_left]
    simp only [norm_smul,unit_norm,mul_one,Real.norm_eq_abs,sq_abs,sq_sqrt hx,
      real_inner_smul_left,real_inner_smul_right,
      (show ⟪(pole:Velocity),(equator:Velocity)⟫_ℝ = 0 from pole_equator),
      (show ⟪(pole:Velocity),(third:Velocity)⟫_ℝ = 0 from pole_third),
      (show ⟪(equator:Velocity),(third:Velocity)⟫_ℝ = 0 from equator_third)]
    ring
  nlinarith [norm_nonneg (latitude c t)]

private theorem cap_controls (hσ : σ ∈ HSL.cap (latitude c t) r) :
    σ ∈ HSL.belt pole c r ∧ t ∈ Icc (dot equator σ-r) (dot equator σ+r) := by
  have hx := coord_lip (σ:Velocity) (latitude c t)
  rw [latitude_x] at hx
  have hy := abs_real_inner_le_norm (equator:Velocity) ((σ:Velocity)-latitude c t)
  rw [unit_norm,one_mul,inner_sub_right,latitude_y] at hy
  have ht := abs_le.mp (hy.trans hσ)
  refine ⟨hx.trans hσ,?_⟩
  unfold dot
  constructor <;> linarith only [ht.1,ht.2]

/-- Integrate a cap along a latitude. Each point of the sphere is counted
on a parameter set of length at most twice the cap radius. -/
theorem belt_area (e : Direction) (hc : |c| ≤ 1/2) (hr : 0 < r) (hu : r ≤ 1) :
    π/512*r ≤ surface.real (HSL.belt e c r) := by
  rw [belt_axis]
  let J := Icc (0:ℝ) (1/4)
  let ρ := (volume : Measure ℝ).restrict J
  let X := {p : ℝ × Direction | p.2 ∈ HSL.cap (latitude c p.1) r}
  let Y := HSL.belt pole c r
  have hm : MeasurableSet X := by
    have hn : Measurable (fun p : ℝ × Direction =>
        ‖(p.2:Velocity)-latitude c p.1‖) :=
      ((measurable_subtype_coe.comp measurable_snd).sub
        ((latitude_continuous _).measurable.comp measurable_fst)).norm
    exact measurableSet_le hn measurable_const
  have hY : MeasurableSet Y := belt_meas _ _ _
  have h : ENNReal.ofReal (π/64*r^2) * ENNReal.ofReal (1/4) ≤
      ENNReal.ofReal (2*r) * surface Y := by
    refine le_trans (b := (ρ.prod surface) X) ?_ ?_
    · rw [Measure.prod_apply hm]
      have hρ : ρ univ = ENNReal.ofReal (1/4) := by
        rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
      rw [← hρ,← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with t ht
      exact (ENNReal.ofReal_le_ofReal (HSL.cap_area (latitude_length hc ht) hr hu).1).trans
        ENNReal.ofReal_toReal_le
    rw [Measure.prod_apply_symm hm,← setLIntegral_const,← lintegral_indicator hY]
    refine lintegral_mono fun σ => ?_
    by_cases hy : σ ∈ Y
    · rw [Set.indicator_of_mem hy]
      refine le_trans (measure_mono (t := Icc (dot equator σ-r) (dot equator σ+r))
        (fun _ ht => (cap_controls ht).2)) ?_
      refine le_trans (Measure.restrict_le_self _) ?_
      rw [Real.volume_Icc,show dot equator σ+r - (dot equator σ-r) = 2*r by ring]
    have hz : (fun t => (t,σ)) ⁻¹' X = ∅ := Set.eq_empty_of_forall_notMem
      fun _ ht => hy (cap_controls ht).1
    rw [hz,measure_empty]
    exact zero_le _
  have hh := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hh
  change π/512*r ≤ (surface Y).toReal
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [hh]

end HSL
end FengWangKac.Boltzmann
