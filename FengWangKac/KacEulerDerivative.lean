import FengWangKac.KacEulerCompact

/-!
# Continuous observables and the weak evolution equation

Density turns continuity on the test space into continuity for every
observable. Applying the same approximation to the generator value
gives convergence of the difference quotients. The fundamental theorem
of calculus then gives the integral identity, including time zero.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace FengWangKac.KacEuler.Trajectory

variable {D E : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {T G : D →ₗ[ℝ] E}
  {ℓ : E →L[ℝ] ℝ} (u : Trajectory T G ℓ)

private theorem approximation (hd : DenseRange T) (v : E) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : D, ∀ᶠ t in 𝓝 s, 2 * ‖v - T y‖ + |t-s| * ‖G y‖ < ε := by
  obtain ⟨y,hy⟩ := hd.exists_dist_lt v (half_pos hε)
  rw [dist_eq_norm] at hy
  have hl : ContinuousAt (fun t : ℝ => 2 * ‖v - T y‖ + |t-s| * ‖G y‖) s := by fun_prop
  refine ⟨y,hl.eventually (gt_mem_nhds ?_)⟩
  simp only [sub_self,abs_zero,zero_mul,add_zero]
  linarith only [hy]

theorem continuous (hd : DenseRange T) (v : E) :
    ContinuousOn (fun t => u.value t v) (Ici 0) := by
  intro s hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy⟩ := approximation (G := G) hd v s hε
  filter_upwards [self_mem_nhdsWithin,hy.filter_mono nhdsWithin_le_nhds] with t ht ht'
  rw [Real.dist_eq]
  exact (action_sub _ _ (u.bounded t) (u.bounded s) v (T y)).trans_lt
    ((add_le_add le_rfl (u.lipschitz y s t hs ht)).trans_lt ht')

theorem derivative (hd : DenseRange T) (x : D) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => u.value t (T x)) (u.value s (G x)) s := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy⟩ := approximation (G := G) hd (G x) s hε
  have hp : ∀ᶠ t in 𝓝[≠] s, 0 < t := nhdsWithin_le_nhds (Ioi_mem_nhds hs)
  filter_upwards [self_mem_nhdsWithin,hp,hy.filter_mono nhdsWithin_le_nhds] with t hn ht ht'
  have hne : t - s ≠ 0 := sub_ne_zero.mpr hn
  rw [Real.dist_eq,slope_def_field,div_sub' hne,abs_div]
  refine lt_of_le_of_lt ?_ ht'
  rw [div_le_iff₀' (abs_pos.mpr hne)]
  exact u.taylor x y s t hs.le ht.le

theorem equation (hd : DenseRange T) (x : D) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => u.value s (G x)) volume 0 t ∧
      u.value t (T x) = ℓ (T x) + ∫ s in (0 : ℝ)..t, u.value s (G x) := by
  have hc (v : E) : ContinuousOn (fun s => u.value s v) (Icc 0 t) :=
    (u.continuous hd v).mono Icc_subset_Ici_self
  have hi : IntervalIntegrable (fun s => u.value s (G x)) volume 0 t :=
    (hc (G x)).intervalIntegrable_of_Icc ht
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hc (T x))
    (fun s hs => u.derivative hd x hs.1) hi,u.initial]
  ring

end FengWangKac.KacEuler.Trajectory
