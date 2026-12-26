import FengWangKac.KacTestTime
import FengWangKac.MovingTestTimeFrozen

/-! # Removing the energy cutoff for bounded smooth observables -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ContDiff Topology
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : ℝ → Configuration n → ℝ}

def cut (m : ℕ) (x : ℝ) := smoothTransition ((m : ℝ) + 1 - x)

theorem cut_smooth (m : ℕ) : ContDiff ℝ ∞ (cut m) :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem cut_mem (m : ℕ) (x : ℝ) : cut m x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem cut_limit (x : ℝ) : Tendsto (fun m => cut m x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with m hm
  exact (smoothTransition.one_of_one_le (show 1 ≤ (m : ℝ) + 1 - x by linarith)).symm

theorem cut_compact (m : ℕ) : HasCompactSupport (cut m ∘ @energy n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (√((m : ℝ) + 1))) ?_
  intro V hV
  have he : energy V ≤ m + 1 :=
    le_of_not_gt fun h => hV (smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))
  rw [mem_closedBall, dist_zero_right]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ((norm_sq_le_energy V).trans he)

theorem continuous_bounded (hP : IsWeakKacSolution P)
    {ψ : Configuration n → ℝ} (hs : ContDiff ℝ ∞ ψ) {B : ℝ} (hb : ∀ V, ‖ψ V‖ ≤ B) :
    ContinuousOn (fun t => ∫ V, ψ V * P t V) (Ici 0) := by
  let χ (m : ℕ) := cut m ∘ @energy n
  have hc (m : ℕ) : ContDiff ℝ ∞ (χ m) := (cut_smooth m).comp contDiff_energy
  let E (m : ℕ) (t : ℝ) (V : Configuration n) := (1 - χ m V) * P t V
  have he (m : ℕ) : Integrable (E m 0) := by
    refine (hP.integrable le_rfl).bdd_mul
      (continuous_const.sub (hc m).continuous).aestronglyMeasurable ⟨1,fun V => ?_⟩
    have hh : χ m V ∈ Icc (0 : ℝ) 1 := cut_mem _ _
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hh.2)]
    exact sub_le_self _ hh.1
  have ht : Tendsto (fun m => ∫ V, E m 0 V) atTop (𝓝 0) := by
    suffices Tendsto (fun m => ∫ V, E m 0 V) atTop (𝓝 (∫ _ : Configuration n, (0 : ℝ))) by simpa
    refine tendsto_integral_of_dominated_convergence (P 0) (fun m => (he m).aestronglyMeasurable)
      (hP.integrable le_rfl) (fun m => ?_) ?_
    · filter_upwards [hP.nonneg 0 le_rfl] with V hv
      have hh : χ m V ∈ Icc (0 : ℝ) 1 := cut_mem _ _
      unfold E
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hh.2) hv)]
      exact mul_le_of_le_one_left hv (sub_le_self _ hh.1)
    · filter_upwards with V
      simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
        (cut_limit (energy V))).mul_const (P 0 V)
  let X (m : ℕ) (t : ℝ) := ∫ V, (χ m * ψ) V * P t V
  have hu : TendstoUniformlyOn X (fun t => ∫ V, ψ V * P t V) atTop (Ici 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(ht.const_mul B).eventually_lt_const (by simpa using hε : B * 0 < ε)]
      with m hm
    intro t h
    have hi := hP.integrable (show 0 ≤ t from h)
    have ha := hP.preservesEnergyLaw h (fun x => 1 - cut m x)
      (continuous_const.sub (cut_smooth m).continuous).measurable (he m)
    have hk : Continuous (χ m * ψ) := ((hc m).mul hs).continuous
    have hd : HasCompactSupport (χ m * ψ) := (cut_compact m).mul_right
    unfold X
    rw [dist_eq_norm,← integral_sub (hi.bdd_mul hs.continuous.aestronglyMeasurable ⟨B,hb⟩)
      (hi.bdd_mul hk.aestronglyMeasurable (hd.exists_bound_of_continuous hk))]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (ha.1.const_mul B) ?_) ?_
    · filter_upwards [hP.nonneg t h] with V hv
      have hh : χ m V ∈ Icc (0 : ℝ) 1 := cut_mem _ _
      rw [Pi.mul_apply,show ψ V * P t V - χ m V * ψ V * P t V =
        ψ V * ((1 - χ m V) * P t V) by ring,norm_mul,
        Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hh.2) hv)]
      exact mul_le_mul_of_nonneg_right (hb V) (mul_nonneg (sub_nonneg.mpr hh.2) hv)
    · rw [integral_const_mul,ha.2]
      exact hm
  apply hu.continuousOn
  filter_upwards with m
  intro t h
  have h' : 0 ≤ t := h
  have ht' : t < t+1 := by linarith
  rw [← continuousWithinAt_inter (Iic_mem_nhds ht'),Ici_inter_Iic]
  exact hP.continuous_compact_test ((hc m).mul hs) (cut_compact m).mul_right
    (h'.trans ht'.le) t ⟨h',ht'.le⟩

end FengWangKac.Sharp.First
