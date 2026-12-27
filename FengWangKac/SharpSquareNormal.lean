import FengWangKac.SharpSquareVariance
import FengWangKac.SharpLowerGaussian

/-! # A normalized density for a negative definite quadratic exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}
open Lower InnerProductSpace
variable {A : Velocity →L[ℝ] Velocity} {a : ℝ}

def partition (A : Velocity →L[ℝ] Velocity) := ∫ v, exp (quad A v)

def normal (A : Velocity →L[ℝ] Velocity) (v : Velocity) := exp (quad A v) / partition A

def Negative (A : Velocity →L[ℝ] Velocity) := ∀ v, v ≠ 0 → quad A v < 0

theorem Negative.partition_pos (h : Negative A) : 0 < partition A := by
  obtain ⟨a,ha,hb⟩ := quad_decay h
  have hi : Integrable (fun v => exp (quad A v)) := by
    refine (gaussian_integrable_velocity ha).mono'
      (continuous_quad A).rexp.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (hb v)
  have he : Function.support (fun v => exp (quad A v)) = univ :=
    Set.eq_univ_of_forall fun v => (exp_pos _).ne'
  apply (integral_pos_iff_support_of_nonneg (fun v => (exp_pos _).le) hi).mpr
  rw [he]
  exact isOpen_univ.measure_pos volume univ_nonempty

theorem Negative.density (h : Negative A) : PositiveDensity (normal A) := by
  refine ⟨fun v => div_pos (exp_pos _) h.partition_pos,?_⟩
  unfold normal
  rw [integral_div]
  exact div_self h.partition_pos.ne'

theorem Negative.profile (h : Negative A) :
    ∃ l > (0:ℝ), ∃ L > (0:ℝ), GaussianProfile l L (normal A) := by
  obtain ⟨a,ha,hb⟩ := quad_decay h
  let c := (partition A)⁻¹
  have hc : 0 < c := inv_pos.mpr h.partition_pos
  refine ⟨min a c,lt_min ha hc,max ‖A‖ c,hc.trans_le (le_max_right _ _),h.density,?_,?_⟩
  · filter_upwards with v
    rw [normal,div_eq_inv_mul]
    refine mul_le_mul (min_le_right _ _) (exp_le_exp.mpr ?_) (exp_pos _).le hc.le
    rw [neg_mul]
    exact (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ c) (sq_nonneg _))).trans
      (neg_le.mp (le_trans (neg_le_abs _) (quad_bound _ _)))
  filter_upwards with v
  rw [normal,div_eq_inv_mul]
  refine mul_le_mul (le_max_right _ c) (exp_le_exp.mpr ((hb v).trans ?_))
    (exp_pos _).le (hc.le.trans (le_max_right _ _))
  exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)

theorem Negative.moment (h : Negative A) (e : Velocity) :
    Integrable (fun v => ⟪e,v⟫_ℝ ^ 2 * normal A v) := by
  obtain ⟨l,hl,L,hL,hf⟩ := h.profile
  refine ((gaussian hl hL hf e).1.add (gaussian hl hL hf (-e)).1).mono' ?_ ?_
  · exact (show Continuous (fun v => ⟪e,v⟫_ℝ ^ 2) by fun_prop).aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable
  filter_upwards with v
  simp only [Pi.add_apply,tilt,inner_neg_left]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.pos v).le),← add_mul]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_two).trans
    (two_sided ⟪e,v⟫_ℝ)) (hf.pos v).le

end FengWangKac.Sharp.Square
