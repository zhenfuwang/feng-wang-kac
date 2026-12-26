import FengWangKac.MomentGrowthProduct
import FengWangKac.CoulombTraceTransfer

/-!
# Absolute integrability of the directed generator

Before interchanging the particles we bound the Coulomb trace and
drift by the same translated inverse-square singularity. No derivative
of the density enters the bound.
-/

noncomputable section
open MeasureTheory Real Metric Set
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

variable {f : Velocity → ℝ} {K : ℝ} {n : ℕ}

theorem directed_eq (n : ℕ) (v w : Velocity) :
    directed n v w =
      ((n:ℝ) + 2) * bracket v ^ n * ⟪v,coulomb (v-w) v⟫_ℝ +
      bracket v ^ (n+2) * (2 / ‖v-w‖) -
      4 * bracket v ^ (n+2) * coulombScalar v (v-w) := by
  by_cases h : v = w
  · simp [h,directed,coulombScalar]
  have hd := norm_sub_pos_iff.mpr h
  have hz : bracket v ^ 2 - bracket w ^ 2 = 2 * ⟪v-w,v⟫_ℝ - ‖v-w‖ ^ 2 := by
    rw [bracket_sq,bracket_sq,norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,
      real_inner_comm w v]
    ring
  rw [directed,hz,coulombScalar]
  field_simp
  ring

private theorem inverse_le (z : Velocity) :
    ‖z‖⁻¹ ≤ 1 + singular 1 z ∧ (‖z‖ ^ 2)⁻¹ ≤ 1 + singular 1 z := by
  by_cases hz : z = 0
  · subst z
    simp [singular]
  have h := norm_pos_iff.mpr hz
  rcases le_total ‖z‖ 1 with hd | hd
  · have hb : z ∈ closedBall (0 : Velocity) 1 := by simpa using hd
    rw [singular,indicator_of_mem hb]
    have he : ‖z‖⁻¹ ≤ (‖z‖ ^ 2)⁻¹ :=
      inv_anti₀ (by positivity : 0 < ‖z‖ ^ 2)
        (by simpa [sq] using mul_le_of_le_one_right h.le hd)
    constructor <;> linarith only [he]
  · have hs := singular_nonneg 1 z
    exact ⟨(inv_le_one_of_one_le₀ hd).trans (le_add_of_nonneg_right hs),
      (inv_le_one_of_one_le₀ (one_le_pow₀ hd)).trans (le_add_of_nonneg_right hs)⟩

private theorem directed_bound (n : ℕ) (v w : Velocity) :
    |directed n v w| ≤ ((n:ℝ)+8) * bracket v ^ (n+3) * (1 + singular 1 (v-w)) := by
  by_cases h : v = w
  · have hv := bracket_pos w
    have hs := singular_nonneg 1 0
    subst v
    simp only [directed,sub_self,coulomb_zero,inner_zero_right,mul_zero,zero_div,abs_zero]
    positivity
  let B := 1 + singular 1 (v-w)
  have ht := norm_sub_pos_iff.mpr h
  have hb : 0 ≤ B := add_nonneg zero_le_one (singular_nonneg _ _)
  have hv := bracket_pos v
  have h₁ : |⟪v,coulomb (v-w) v⟫_ℝ| ≤ bracket v ^ 2 * B := by
    refine (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _)).trans ?_)
    rw [← mul_div_assoc,← sq,div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) _)
      (inverse_le _).1 (by positivity) (by positivity)
  have h₂ : |2 / ‖v-w‖| ≤ 2 * B := by
    rw [abs_of_nonneg (by positivity),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inverse_le _).1 zero_le_two
  have h₃ : |coulombScalar v (v-w)| ≤ bracket v * B := by
    rw [coulombScalar,abs_div,abs_of_nonneg (by positivity : 0 ≤ ‖v-w‖ ^ 3)]
    refine (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul (norm_le_bracket v) (inverse_le (v-w)).2
      (by positivity) hv.le)
    exact le_of_eq (by field_simp)
  rw [directed_eq]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul (bracket v ^ _),abs_mul (4 * _),abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+2)*bracket v ^ n),
    abs_of_nonneg (by positivity : 0 ≤ bracket v ^ (n+2)),abs_of_nonneg (by positivity : 0 ≤ 4 * bracket v ^ (n+2))]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    (mul_le_mul_of_nonneg_left h₃ (by positivity))) ?_
  have hs := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (bracket_ge_one v) (by omega : n+2 ≤ n+3)) hb
  have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (n:ℝ)+4)
  change _ ≤ ((n:ℝ)+8) * bracket v ^ (n+3) * B
  simp only [pow_add] at hh ⊢
  linarith only [hh]

private theorem directed_measurable (n : ℕ) :
    Measurable (Function.uncurry (directed n)) := by
  have hc : Continuous bracket := by unfold bracket; fun_prop
  have hm := hc.measurable
  unfold Function.uncurry directed
  simp only [coulomb_quadratic,cross_norm_sq]
  fun_prop

theorem Data.directed_integral (h : Data n K f) (v : Velocity) :
    Integrable (fun w => directed n v w * f w) ∧
    (∫ w, ‖directed n v w * f w‖) ≤
      ((n:ℝ)+8) * bracket v ^ (n+3) * (1 + K * ∫ z, fluxSingularity z) := by
  obtain ⟨hi,hh⟩ := h.singular_bound zero_lt_one v
  let C := ((n:ℝ)+8) * bracket v ^ (n+3)
  have hv := bracket_pos v
  have hc : 0 ≤ C := by unfold C; positivity
  have h₀ := (h.integrable.add'' hi).const_mul C
  have he (w : Velocity) : ‖directed n v w * f w‖ ≤ C * (f w + singular 1 (v-w) * f w) := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (h.nonneg w)]
    refine (mul_le_mul_of_nonneg_right (directed_bound n v w) (h.nonneg w)).trans_eq ?_
    unfold C
    ring
  have hg : Integrable (fun w => directed n v w * f w) :=
    h₀.mono' (((directed_measurable n).comp (measurable_const.prodMk measurable_id)).mul
      h.continuous.measurable).aestronglyMeasurable (ae_of_all _ he)
  refine ⟨hg,(integral_mono hg.norm h₀ he).trans ?_⟩
  rw [integral_const_mul,integral_add h.integrable hi,h.mass]
  rw [one_mul] at hh
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hc

theorem Data.product_directed (h : Data n K f) :
    Integrable (weighted f (directed n)) (volume.prod volume) := by
  apply h.product_integrable (directed_measurable _) (fun v => (h.directed_integral v).1)
    _ (fun v => (h.directed_integral v).2)
  refine ((h.moment.const_mul ((n:ℝ)+8)).mul_const (1 + K * ∫ z, fluxSingularity z)).congr
    (ae_of_all _ fun v => ?_)
  dsimp only
  ring

end FengWangKac.MomentGrowth
