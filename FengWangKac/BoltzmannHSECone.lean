import FengWangKac.BoltzmannHSEOperator

/-! # A widening Gaussian absorbs the linear hard-sphere frequency

For a short interval the exponent loses at most half its initial value.
The lifetime uses only the amplitude and decay of the upper Gaussian.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}


def pressure (C a : ℝ) := budget (C * exp 1) (a/2)

def expansion (C a : ℝ) := 1 + 8 * pressure C a

def lifetime (C a : ℝ) := min 1 (a/2) / expansion C a

def roof (C a t : ℝ) := bell (C * exp (expansion C a*t)) (a-expansion C a*t)

theorem pressure_nonneg (hC : 0 ≤ C) (a : ℝ) : 0 ≤ pressure C a :=
  budget_nonneg (mul_nonneg hC (exp_pos _).le) _

theorem expansion_pos (hC : 0 ≤ C) (a : ℝ) : 0 < expansion C a :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) (pressure_nonneg hC a))

theorem lifetime_pos (hC : 0 ≤ C) (ha : 0 < a) : 0 < lifetime C a :=
  div_pos (lt_min one_pos (half_pos ha)) (expansion_pos hC _)

theorem roof_eq (C a t : ℝ) (v : Velocity) :
    roof C a t v = bell C a v * exp ((expansion C a*linearEnergy v)*t) := by
  rw [roof,bell,bell,mul_assoc,mul_assoc,← exp_add,← exp_add,linearEnergy]
  congr 2
  ring

theorem roof_zero (C a : ℝ) (v : Velocity) : roof C a 0 v = bell C a v := by
  rw [roof_eq,mul_zero,exp_zero,mul_one]

theorem roof_base (hC : 0 ≤ C) (ht : 0 ≤ t) (v : Velocity) :
    bell C a v ≤ roof C a t v := by
  rw [roof_eq]
  exact le_mul_of_one_le_right (mul_nonneg hC (exp_pos _).le)
    (one_le_exp (mul_nonneg (mul_nonneg (expansion_pos hC _).le (linearEnergy_pos _).le) ht))

theorem roof_nonneg (hC : 0 ≤ C) (a t : ℝ) (v : Velocity) : 0 ≤ roof C a t v :=
  mul_nonneg (mul_nonneg hC (exp_pos _).le) (exp_pos _).le

theorem roof_continuous (C a : ℝ) (v : Velocity) : Continuous (fun t => roof C a t v) := by
  simp_rw [roof_eq]
  fun_prop

theorem roof_integral (C a t : ℝ) (v : Velocity) :
    (∫ r in (0:ℝ)..t, expansion C a * linearEnergy v * roof C a r v) =
      roof C a t v - bell C a v := by
  rw [← roof_zero C a v]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => roof C a r v)
  · intro r _
    simp_rw [roof_eq]
    convert (((hasDerivAt_id' r).const_mul (expansion C a * linearEnergy v)).exp.const_mul
      (bell C a v)) using 1
    ring
  exact (continuous_const.mul (roof_continuous C a v)).intervalIntegrable _ _

theorem roof_parameters (hC : 0 ≤ C) (ht : t ≤ lifetime C a) :
    C * exp (expansion C a*t) ≤ C * exp 1 ∧ a/2 ≤ a - expansion C a*t := by
  have hx := (le_div_iff₀' (expansion_pos hC _)).mp ht
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hx.trans (min_le_left _ _))) hC,
    by linarith only [hx.trans (min_le_right _ _)]⟩

theorem roof_top (hC : 0 ≤ C) (ht : t ≤ lifetime C a) (v : Velocity) :
    roof C a t v ≤ bell (C * exp 1) (a/2) v :=
  bell_order (mul_nonneg hC (exp_pos _).le) (roof_parameters hC ht).1
    (roof_parameters hC ht).2 v

structure Cone (u : ℝ → Velocity → ℝ) (T C a : ℝ) : Prop where
  amplitude : 0 ≤ C
  decay : 0 < a
  small : T ≤ lifetime C a
  measurable : Measurable (Function.uncurry u)
  nonneg : ∀ t ∈ Icc 0 T, ∀ v, 0 ≤ u t v
  upper : ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ roof C a t v

namespace Cone

theorem slice (hu : Cone u T C a) (t : ℝ) : Measurable (u t) :=
  hu.measurable.comp (measurable_const.prodMk measurable_id)

theorem band (hu : Cone u T C a) (ht : t ∈ Icc 0 T) :
    Band (u t) (C*exp (expansion C a*t)) (a-expansion C a*t) :=
  ⟨hu.slice _,hu.nonneg _ ht,hu.upper _ ht,
    (half_pos hu.decay).trans_le (roof_parameters hu.amplitude (ht.2.trans hu.small)).2⟩

theorem enlarged (hu : Cone u T C a) (ht : t ∈ Icc 0 T) :
    Band (u t) (C * exp 1) (a/2) :=
  ⟨hu.slice _,hu.nonneg _ ht,
    fun v => (hu.upper _ ht v).trans (roof_top hu.amplitude (ht.2.trans hu.small) v),
    half_pos hu.decay⟩

theorem cost (hu : Cone u T C a) (ht : t ∈ Icc 0 T) :
    budget (C*exp (expansion C a*t)) (a-expansion C a*t) ≤ pressure C a := by
  have hp := roof_parameters hu.amplitude (ht.2.trans hu.small)
  exact budget_le (mul_nonneg hu.amplitude (exp_pos _).le) hp.1 hp.2 (half_pos hu.decay)

theorem collision (hu : Cone u T C a) (ht : t ∈ Icc 0 T) (v : Velocity) :
    ‖Q sphereRate (u t) (u t) v‖ ≤ expansion C a * linearEnergy v * roof C a t v := by
  rw [Real.norm_eq_abs]
  have hh : 2 * budget (C*exp (expansion C a*t)) (a-expansion C a*t) ≤ expansion C a := by
    have hh : expansion C a = 1 + 8 * pressure C a := rfl
    linarith only [hu.cost ht,pressure_nonneg hu.amplitude a,hh]
  exact ((hu.band ht).collision v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (linearEnergy_pos _).le)
      (roof_nonneg hu.amplitude _ _ _))

theorem interval (hu : Cone u T C a) (ht : t ∈ Icc 0 T) (v : Velocity) :
    IntervalIntegrable (fun r => Q sphereRate (u r) (u r) v) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  have h : Continuous (fun r => expansion C a * linearEnergy v * roof C a r v) :=
    continuous_const.mul (roof_continuous C a v)
  refine (h.continuousOn.integrableOn_compact isCompact_Icc).mono'
    ((measurable_Q _ hu.measurable).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact hu.collision ⟨hr.1,hr.2.trans ht.2⟩ v

theorem integral (hu : Cone u T C a) (ht : t ∈ Icc 0 T) (v : Velocity) :
    (∫ r in (0:ℝ)..t, Q sphereRate (u r) (u r) v) ≤ roof C a t v - bell C a v := by
  rw [← roof_integral]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le ht.1
    (ae_of_all _ fun _ hr => hu.collision ⟨hr.1.le,hr.2.trans ht.2⟩ v)
    ((continuous_const.mul (roof_continuous C a v)).intervalIntegrable _ _)

theorem contraction (hu : Cone u T C a) (hu' : Cone u' T C a) (hd : 0 ≤ δ)
    (hh : ∀ r ∈ Icc 0 T, ∀ v, |u r v - u' r v| ≤ δ * roof C a r v)
    (ht : t ∈ Icc 0 T) (v : Velocity) :
    |(∫ r in (0:ℝ)..t, Q sphereRate (u r) (u r) v) -
      (∫ r in (0:ℝ)..t, Q sphereRate (u' r) (u' r) v)| ≤ δ/2 * roof C a t v := by
  rw [← intervalIntegral.integral_sub (hu.interval ht v) (hu'.interval ht v),
    ← Real.norm_eq_abs]
  let F (r : ℝ) := δ/2 * (expansion C a * linearEnergy v * roof C a r v)
  have hc : Continuous F := continuous_const.mul (continuous_const.mul (roof_continuous C a v))
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le (g := F) ht.1 ?_
    (hc.intervalIntegrable _ _)) ?_
  · filter_upwards with r hr
    have hs : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.trans ht.2⟩
    have he : (4*δ) * budget (C*exp (expansion C a*r)) (a-expansion C a*r) ≤
        (δ/2) * expansion C a := by
      have hq : expansion C a = 1 + 8 * pressure C a := rfl
      linarith only [mul_le_mul_of_nonneg_left (hu.cost hs) hd,hd,congrArg (δ * ·) hq]
    rw [Real.norm_eq_abs]
    refine ((hu.band hs).difference (hu'.band hs) (hh _ hs) v).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (linearEnergy_pos v).le)
      (roof_nonneg hu.amplitude a r v)).trans_eq ?_
    unfold F
    ring
  · unfold F
    rw [intervalIntegral.integral_const_mul,roof_integral]
    exact mul_le_mul_of_nonneg_left (sub_le_self _
      (show 0 ≤ bell C a v from mul_nonneg hu.amplitude (exp_pos _).le)) (div_nonneg hd (by norm_num))

end Cone

end FengWangKac.Boltzmann.HSE
