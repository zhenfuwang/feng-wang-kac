import FengWangKac.SharpFirstCore
import FengWangKac.FluxCutoff

/-! # Passing the compact entropy inequalities to all velocities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ContDiff
namespace FengWangKac.Sharp.First

variable {n : ℕ} {hn : 1 ≤ n} {P : ℝ → Configuration n → ℝ}
  {A : ℝ → Configuration n → Configuration n} {g f : ℝ → Velocity → ℝ}
  {J : ℝ → Velocity → Velocity} {T : ℝ}

def cutoff (m : ℕ) := fluxCutoff (m+1)

theorem cutoff_smooth (m : ℕ) : ContDiff ℝ ∞ (cutoff m) := fluxCutoff_smooth _

theorem cutoff_compact (m : ℕ) : HasCompactSupport (cutoff m) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (2 * ((m : ℝ)+1)))
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_le_bracket v).trans (le_of_not_gt fun h =>
    hv (fluxCutoff_zero (by positivity : (0:ℝ) < m+1) h.le))

theorem cutoff_eventually (v : Velocity) :
    ∀ᶠ m in atTop, cutoff m v = 1 ∧ gradient (cutoff m) v = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (bracket v))]
    with m hm
  have hh : bracket v ≤ m+1 := by linarith
  refine ⟨fluxCutoff_one hh,?_⟩
  rw [cutoff,gradient,fluxCutoff_derivative_zero hh,map_zero]

theorem cutoff_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ m v, ‖gradient (cutoff m) v‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := fluxCutoff_uniform
  refine ⟨B,hB,fun m v => ?_⟩
  rw [cutoff,gradient,LinearIsometryEquiv.norm_map]
  exact h _ (by positivity) _

theorem Evolution.local_limit (h : Evolution hn P A g f J T) (t) (ht : 0 ≤ t) :
    Tendsto (fun m => localValue (cutoff m) (g t) (f t)) atTop (𝓝 (entropy (g t) (f t))) := by
  have hi := h.value_integrable t ht
  refine tendsto_integral_of_dominated_convergence (fun v => ‖value (g t v) (f t v)‖)
    (fun m => (cutoff_smooth m).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    hi.norm (fun m => ?_) ?_
  · filter_upwards with v
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ cutoff m v from fluxCutoff_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (fluxCutoff_le_one _ _)
  · filter_upwards with v
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually v] with m hm
    rw [hm.1,one_mul]

theorem Evolution.exhaust (h : Evolution hn P A g f J T) (ht : 0 ≤ T)
    {b j : ℝ → ℝ} (hi : IntegrableOn b (Ioc 0 T))
    (hd : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      (∀ m, ‖localRate P A g f J (cutoff m) s‖ ≤ b s) ∧
      Tendsto (fun m => localRate P A g f J (cutoff m) s) atTop (𝓝 (j s))) :
    IntervalIntegrable j volume 0 T ∧
    ∀ t ∈ Icc 0 T, entropy (g t) (f t) - entropy (g 0) (f 0) ≤ ∫ s in (0:ℝ)..t, j s := by
  let X (m : ℕ) := localRate P A g f J (cutoff m)
  have hx (m : ℕ) := h.local_chain ht (χ := cutoff m) (fluxCutoff_nonneg _)
    (cutoff_smooth m) (cutoff_compact m)
  have hm (m : ℕ) : AEStronglyMeasurable (X m) (volume.restrict (Ioc 0 T)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hx m).1).aestronglyMeasurable
  have hl : ∀ᵐ s ∂volume.restrict (Ioc 0 T), Tendsto (fun m => X m s) atTop (𝓝 (j s)) :=
    hd.mono fun _ hs => hs.2
  constructor
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_)
    filter_upwards [hd] with s hs
    exact le_of_tendsto hs.2.norm (Eventually.of_forall hs.1)
  · intro t hu
    have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right hu.2
    have hv : Tendsto (fun m => ∫ s in Ioc 0 t, X m s) atTop (𝓝 (∫ s in Ioc 0 t, j s)) := by
      refine tendsto_integral_of_dominated_convergence b
        (fun m => (hm m).mono_measure (Measure.restrict_mono hs le_rfl)) (hi.mono_set hs)
        (fun m => ae_restrict_of_ae_restrict_of_subset hs (hd.mono fun s h => h.1 m))
        (ae_restrict_of_ae_restrict_of_subset hs hl)
    rw [intervalIntegral.integral_of_le hu.1]
    refine le_of_tendsto_of_tendsto
      ((h.local_limit t hu.1).sub (h.local_limit 0 le_rfl)) hv ?_
    filter_upwards with m
    simpa only [intervalIntegral.integral_of_le hu.1] using (hx m).2 t hu

end FengWangKac.Sharp.First
