import FengWangKac.ProjectedDefectMoments

/-!
# The projection as a regular function of five empirical moments

The denominator of each coefficient is bounded below on good
configurations. We replace reciprocals near zero by smooth functions
and use the mean value theorem on a fixed ball of moment data. The
derivative bound is therefore independent of the particle count.
-/

noncomputable section
open Real Finset Metric Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.ProjectedDefect

variable {N : ℕ} {J : Velocity → Velocity} {B c : ℝ}

def reciprocal (c x : ℝ) :=
  x / (x ^ 2 + smoothTransition (1 - x ^ 2 / (c / 2) ^ 2))

private theorem reciprocal_smooth (c : ℝ) : ContDiff ℝ 1 (reciprocal c) := by
  have hs : ContDiff ℝ 1 (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
  refine contDiff_id.div (hs.add (smoothTransition.contDiff.comp
    (contDiff_const.sub (hs.div_const _)))) ?_
  intro x
  by_cases hx : x = 0
  · subst x
    simp [smoothTransition.one_of_one_le le_rfl]
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (smoothTransition.nonneg _)).ne'

theorem reciprocal_eq (hc : 0 < c) {x : ℝ} (hx : c / 2 ≤ x) :
    reciprocal c x = x⁻¹ := by
  have hx' : 0 < x := (half_pos hc).trans_le hx
  have hh := (one_le_div (by positivity : 0 < (c / 2) ^ 2)).mpr
    (pow_le_pow_left₀ (half_pos hc).le hx 2)
  rw [reciprocal, smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh), add_zero]
  field_simp

def center (c : ℝ) (x : Data) := reciprocal c x.1 • x.2.1

def spread (c : ℝ) (x : Data) := x.2.2.1 - ⟪center c x, x.2.1⟫_ℝ

def slope (c : ℝ) (x : Data) :=
  reciprocal c (spread c x) * (⟪center c x, x.2.2.2.1⟫_ℝ - x.2.2.2.2)

/-- The intercept and slope on the good region, extended to all data. -/
def coefficients (c : ℝ) (x : Data) : Velocity × ℝ :=
  (reciprocal c x.1 • (-x.2.2.2.1) - slope c x • center c x, slope c x)

private theorem center_smooth (c : ℝ) : ContDiff ℝ 1 (center c) :=
  ((reciprocal_smooth c).comp contDiff_fst).smul contDiff_snd.fst

private theorem spread_smooth (c : ℝ) : ContDiff ℝ 1 (spread c) :=
  contDiff_snd.snd.fst.sub ((center_smooth c).inner ℝ contDiff_snd.fst)

theorem coefficients_smooth (c : ℝ) : ContDiff ℝ 1 (coefficients c) := by
  have hs : ContDiff ℝ 1 (slope c) :=
    ((reciprocal_smooth c).comp (spread_smooth c)).mul
      (((center_smooth c).inner ℝ contDiff_snd.snd.snd.fst).sub contDiff_snd.snd.snd.snd)
  exact ((((reciprocal_smooth c).comp contDiff_fst).smul
    contDiff_snd.snd.snd.fst.neg).sub (hs.smul (center_smooth c))).prodMk hs

def coeff (c : ℝ) (J : Velocity → Velocity) (V : Configuration N) :=
  coefficients c (average J V)

structure CoefficientBound (c B D : ℝ) : Prop where
  pos : 0 < D
  deriv : ∀ x : Data, ‖x‖ ≤ B → ‖fderiv ℝ (coefficients c) x‖ ≤ D

theorem exists_coefficientBound (c B : ℝ) : ∃ D, CoefficientBound c B D := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : Data) B).exists_bound_of_continuousOn
    ((coefficients_smooth c).continuous_fderiv le_rfl).continuousOn
  exact ⟨max 1 A, zero_lt_one.trans_le (le_max_left _ _), fun x hx =>
    (hA x (by simpa using hx)).trans (le_max_right _ _)⟩

variable {D : ℝ}

theorem CoefficientBound.value (h : CoefficientBound c B D) {x : Data} (hx : ‖x‖ ≤ B) :
    ‖coefficients c x‖ ≤ D * (‖x.2.2.2.1‖ + |x.2.2.2.2|) := by
  let y : Data := (x.1,x.2.1,x.2.2.1,0,0)
  have hy : ‖y‖ ≤ B := by
    have hb := (norm_nonneg _).trans hx
    simp only [y, Prod.norm_def, norm_zero, max_le_iff] at hx ⊢
    exact ⟨hx.1,hx.2.1,hx.2.2.1,hb,hb⟩
  have hb : ∀ z ∈ closedBall (0 : Data) B, ‖fderiv ℝ (coefficients c) z‖ ≤ D :=
    fun z hz => h.deriv z (by simpa using hz)
  have hm := (convex_closedBall (0 : Data) B).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (coefficients_smooth c).differentiable le_rfl z) hb
    (show y ∈ closedBall 0 B by simpa using hy) (show x ∈ closedBall 0 B by simpa using hx)
  have hz : coefficients c y = 0 := by simp [coefficients, slope, y]
  rw [hz, sub_zero] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ h.pos.le)
  simp only [y, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self,
    norm_zero, max_le_iff, Real.norm_eq_abs]
  have ht : 0 ≤ ‖x.2.2.2.1‖ + |x.2.2.2.2| := by positivity
  exact ⟨ht, ht, ht, le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩

theorem average_eq (J : Velocity → Velocity) (V : Configuration N) :
    average J V =
      (weightTotal V / N, (N : ℝ)⁻¹ • ∑ i, particleWeights V i • V i,
        (∑ i, particleWeights V i * ‖V i‖ ^ 2) / N, (N : ℝ)⁻¹ • ∑ i, J (V i),
        (∑ i, ⟪V i, J (V i)⟫_ℝ) / N) := by
  ext <;> simp only [average, sample, weightTotal, particleWeights, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sum, Prod.snd_sum, smul_eq_mul, div_eq_inv_mul]

theorem CoefficientBound.coeff_le (h : CoefficientBound c B D) (hj : BoundedField J B)
    (V : Configuration N) : ‖coeff c J V‖ ≤ D *
      (‖(N : ℝ)⁻¹ • ∑ i, J (V i)‖ + |(∑ i, ⟪V i, J (V i)⟫_ℝ) / N|) := by
  have hv := h.value (hj.average_le V)
  rw [average_eq] at hv
  rw [coeff, average_eq]
  exact hv

theorem CoefficientBound.derivative (h : CoefficientBound c B D) (hj : BoundedField J B)
    (V : Configuration N) (i : Fin N) :
    DifferentiableAt ℝ (fun v => coeff c J (Function.update V i v)) (V i) ∧
    ‖fderiv ℝ (fun v => coeff c J (Function.update V i v)) (V i)‖ ≤
      D * (B * bracket (V i) / N) := by
  obtain ⟨hd, h₁⟩ := hj.average_deriv V i
  have hh := (((coefficients_smooth c).differentiable le_rfl _).hasFDerivAt.comp (V i)
    hd.hasFDerivAt)
  refine ⟨hh.differentiableAt, ?_⟩
  change ‖fderiv ℝ (coefficients c ∘ (fun v => average J (Function.update V i v))) (V i)‖ ≤ _
  rw [hh.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (h.deriv _ (hj.average_le _)) h₁ (norm_nonneg _) h.pos.le)

end FengWangKac.ProjectedDefect
