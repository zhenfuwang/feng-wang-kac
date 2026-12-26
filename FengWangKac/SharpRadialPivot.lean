import FengWangKac.SharpScalarPivot
import FengWangKac.SharpRadialFlux

/-!
# A conditional exponential bound for radial flux fluctuations

The cap follows from total energy and the definition of a crowded
label. The conditional event can depend on all the other velocities.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace Classical

namespace FengWangKac.Sharp

variable {N : ℕ} {f : Velocity → ℝ} {G H B R K c M a D L : ℝ}

theorem radial_center (h : FluxBounds f G H) (e : ExponentialEnergy f c M)
    (R : ℝ) (v : Velocity) : (∫ w, radialTest f R v w * f w) = 0 := by
  have hi := (h.smallFlux_integral_bound e R v).1
  have hj := e.density_integrable.smul_const (smallMeanFlux f R v)
  have iX : Integrable (fun w => f w • centeredSmallFlux f R v w) := by
    simpa only [centeredSmallFlux, smul_sub, Pi.sub_def] using hi.sub hj
  have hx : (∫ w, f w • centeredSmallFlux f R v w) = 0 := by
    simp only [centeredSmallFlux, smul_sub]
    rw [integral_sub hi hj, integral_smul_const, e.mass, one_smul]
    exact sub_self _
  have hp := (innerSL ℝ v).integral_comp_comm iX
  rw [hx,map_zero] at hp
  refine Eq.trans (integral_congr_ae ?_) hp
  filter_upwards with w
  change _ = ⟪v,f w • centeredSmallFlux f R v w⟫_ℝ
  rw [real_inner_smul_right,mul_comm,radialTest]

structure RadialScale (B K L c M a D : ℝ) : Prop where
  pos : 0 < B
  tilt : 0 < a
  var : 0 < D
  radius : 2*a*(2*B) ≤ c
  moment : 2*((2*B)^2*(6/c)^3)*M ≤ D^2
  cap : 2*B*(K+L) ≤ 4*a*D^2

theorem radial_moment (h : FluxBounds f G H) (hb : RadialBound f G H R B)
    (e : ExponentialEnergy f c M) (hs : RadialScale B K L c M a D) (v : Velocity) :
    LocalMomentBound volume f (radialTest f R v) (a/bracket v) (D*√(bracket v)) := by
  have hu := radial_bound h hb v
  have hm : Measurable (radialTest f R v) :=
    (show Continuous (fun w : Velocity => ⟪v,w⟫_ℝ) from continuous_const.inner continuous_id).measurable.comp
      ((h.measurable_smallFlux_right R v).sub_const _)
  refine cubic_moment (bracket_ge_one v) hs.tilt (mul_pos zero_lt_two hs.pos)
    hm (fun w => (hu w).1) (fun w => (hu w).2.1) hs.radius ?_ e (radial_center h e R v)
  rw [mul_pow D,sq_sqrt (bracket_pos v).le]
  exact hs.moment.trans (le_mul_of_one_le_right (sq_nonneg _) (bracket_ge_one _))

theorem radial_cap (h : FluxBounds f G H) (hb : RadialBound f G H R B)
    (hs : RadialScale B K L c M a D) (v : Velocity) (W : Configuration N)
    (he : energy W ≤ K * (N+1:ℝ))
    (ht : bracket v * velocityTailSum (bracket v/2) W ≤ L * (N+1:ℝ)) :
    |∑ j, radialTest f R v (W j)| ≤ 4*a*D^2*(N+1:ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s := univ) fun j _ => (radial_bound h hb v (W j)).2.2).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add he ht)
    (mul_pos zero_lt_two hs.pos).le) ?_
  rw [← add_mul,← mul_assoc (2*B)]
  exact mul_le_mul_of_nonneg_right hs.cap (by positivity)

def admissible (K L : ℝ) (i : Fin N) : Set (Configuration N) :=
  lowEnergy K N ∩ {V | crowded L V i}ᶜ

def radialExponent (K L b : ℝ) (f : Velocity → ℝ) (R : ℝ) (i : Fin N) :
    Configuration N → ℝ :=
  (admissible K L i).indicator (fun V =>
    b * N / bracket (V i) * ⟪V i,smallFluxTest f R V i⟫_ℝ ^ 2)

theorem measurableSet_admissible (K L : ℝ) (i : Fin N) :
    MeasurableSet (admissible K L i) :=
  measurableSet_lowEnergy.inter (measurableSet_crowded L i).compl

theorem measurable_radialExponent (h : FluxBounds f G H) (hi : Integrable f)
    (K L b R : ℝ) (i : Fin N) : Measurable (radialExponent K L b f R i) := by
  have hb : Measurable (fun V : Configuration N => bracket (V i)) :=
    (show Continuous bracket by unfold bracket; fun_prop).measurable.comp (measurable_pi_apply i)
  have hu : Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  have hw := hu.measurable.comp ((measurable_pi_apply i).prodMk (h.measurable_smallFluxTest hi R i))
  exact ((measurable_const.div hb).mul (hw.pow_const 2)).indicator (measurableSet_admissible K L i)

end FengWangKac.Sharp
