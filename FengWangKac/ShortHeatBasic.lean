import FengWangKac.FluxEnvelope

/-!
# Three-dimensional heat regularization

The initial density may have arbitrary positive finite mass. Its Gaussian
upper bound has unit prefactor. No derivative of the datum is assumed.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.ShortHeat

def kernel (s : ℝ) (z : Velocity) : ℝ :=
  (4 * π * s) ^ (-(3 / 2) : ℝ) * exp (-‖z‖ ^ 2 / (4 * s))

def flow (g : Velocity → ℝ) (s : ℝ) (x : Velocity) : ℝ :=
  ∫ y, kernel s (x-y) * g y

def fisher (g : Velocity → ℝ) (s : ℝ) (x : Velocity) : ℝ :=
  ‖gradient (flow g s) x‖ ^ 2 / flow g s x

def weightedFisher (g : Velocity → ℝ) (s : ℝ) (x : Velocity) : ℝ :=
  (1 + ‖x‖ ^ 2)^2 * fisher g s x

structure Admissible (α : ℝ) (g : Velocity → ℝ) : Prop where
  measurable : Measurable g
  bounds : ∀ᵐ x ∂volume, 0 ≤ g x ∧ g x ≤ exp (-α * ‖x‖^2)
  mass : 0 < ∫ x, g x

variable {s α : ℝ} {g : Velocity → ℝ}

theorem kernel_pos (hs : 0 < s) (z : Velocity) : 0 < kernel s z := by
  unfold kernel
  positivity

theorem kernel_integral (hs : 0 < s) : (∫ z, kernel s z) = 1 := by
  have e (z : Velocity) : -‖z‖ ^ 2 / (4 * s) = -(1 / (4 * s)) * ‖z‖ ^ 2 := by ring
  unfold kernel
  simp_rw [e]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    show Module.finrank ℝ Velocity = 3 by simp [Velocity],
    show π / (1 / (4 * s)) = 4 * π * s by field_simp, Nat.cast_ofNat,
    ← rpow_add (by positivity), neg_add_cancel, rpow_zero]

theorem kernel_integrable (hs : 0 < s) : Integrable (kernel s) :=
  Integrable.of_integral_ne_zero ((kernel_integral hs).trans_ne one_ne_zero)

theorem kernel_shift (hs : 0 < s) (x : Velocity) : (∫ y, kernel s (x-y)) = 1 := by
  rw [integral_sub_left_eq_self, kernel_integral hs]

theorem kernel_integrable_shift (hs : 0 < s) (x : Velocity) :
    Integrable (fun y => kernel s (x-y)) :=
  (integrable_comp_sub_left (kernel s) x).mpr (kernel_integrable hs)

theorem Admissible.integrable (h : Admissible α g) : Integrable g :=
  Integrable.of_integral_ne_zero h.mass.ne'

theorem Admissible.unit_bound (h : Admissible α g) (hα : 0 < α) :
    ∀ᵐ y ∂volume, g y ∈ Icc 0 1 := by
  filter_upwards [h.bounds] with y hy
  exact ⟨hy.1,hy.2.trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg _)))⟩

theorem kernel_continuous (s : ℝ) : Continuous (kernel s) := by
  unfold kernel
  fun_prop

theorem kernel_le (hs : 0 < s) (z : Velocity) :
    kernel s z ≤ (4 * π * s) ^ (-(3 / 2) : ℝ) := by
  unfold kernel
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

theorem flow_integrable {g : Velocity → ℝ} (hg : Integrable g) (hs : 0 < s) (x : Velocity) :
    Integrable (fun y => kernel s (x-y) * g y) := by
  refine hg.bdd_mul ((kernel_continuous s).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable ⟨(4 * π * s) ^ (-(3 / 2) : ℝ), fun y => ?_⟩
  rw [Real.norm_of_nonneg (kernel_pos hs _).le]
  exact kernel_le hs _

theorem Admissible.flow_pos (h : Admissible α g) (hs : 0 < s) (x : Velocity) :
    0 < flow g s x := by
  have hn : ∀ᵐ y ∂volume, 0 ≤ kernel s (x-y) * g y :=
    h.bounds.mono fun y hy => mul_nonneg (kernel_pos hs _).le hy.1
  refine (integral_nonneg_of_ae hn).lt_of_ne ?_
  intro hzero
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (flow_integrable h.integrable hs x)).mp hzero.symm
  refine h.mass.ne' (integral_eq_zero_of_ae ?_)
  filter_upwards [he] with y hy
  exact (mul_eq_zero.mp hy).resolve_left (kernel_pos hs _).ne'

theorem Admissible.flow_le_one (h : Admissible α g) (hα : 0 < α) (hs : 0 < s)
    (x : Velocity) : flow g s x ≤ 1 := by
  refine (integral_mono_ae (flow_integrable h.integrable hs x)
    (kernel_integrable_shift hs x) ?_).trans_eq (kernel_shift hs x)
  filter_upwards [h.unit_bound hα] with y hy
  exact mul_le_of_le_one_right (kernel_pos hs _).le hy.2

end FengWangKac.ShortHeat
