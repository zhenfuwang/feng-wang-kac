import FengWangKac.KacRoundConvolution

/-!
# Almost everywhere convergence of radial mollifiers

The kernels are bounded by a constant times the reciprocal of the
volume of the enclosing configuration ball. Lebesgue differentiation
therefore controls both the mollified value and the mean absolute
oscillation, for either radius used in the gradient estimate.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Filter Set
open scoped Topology

namespace FengWangKac

variable {N : ℕ} {g : Configuration N → ℝ}

namespace KacRound

private theorem kernel_height {a : ℝ} (ha : 0 < a) (V W : Configuration N) :
    |kernel a (V-W)| ≤ (volume.real (closedBall (0 : Configuration N) 1) / mass N) /
      volume.real (closedBall V (1 / a)) := by
  have hb : 0 < volume.real (closedBall (0 : Configuration N) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  rw [abs_of_nonneg (kernel_nonneg ha _)]
  refine (kernel_le ha _).trans_eq ?_
  rw [addHaar_real_closedBall' _ V (by positivity : 0 ≤ 1 / a),div_pow,one_pow]
  unfold gain
  field_simp

private theorem kernel_limit {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (V : Configuration N) {z : ℝ} (hg : LocallyIntegrable g volume)
    (h : Tendsto (fun n => ⨍ W in closedBall V (1 / a n), ‖g W - z‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ W, kernel (a n) (V-W) * g W) atTop (𝓝 z) := by
  apply tendsto_integral_smul_of_tendsto_average_norm_sub
    (g := fun n W => kernel (a n) (V-W))
    (volume.real (closedBall (0 : Configuration N) 1) / mass N) h
  · exact Eventually.of_forall fun _ => hg.integrableOn_isCompact (isCompact_closedBall _ _)
  · exact tendsto_const_nhds.congr fun n => (kernel_shift (ha n) V).symm
  · filter_upwards with n W hw
    have ht : V - W ∈ tsupport (kernel (a n)) := subset_tsupport _ hw
    have hh := scaled_tsupport _ (ha n) ht
    rw [mem_closedBall,dist_zero_right] at hh
    rwa [mem_closedBall,dist_comm,dist_eq_norm]
  · exact Eventually.of_forall fun n W => kernel_height (ha n) V W

theorem approximate {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ht : Tendsto (fun n => 1 / a n) atTop (𝓝 0)) (hg : LocallyIntegrable g volume) :
    ∀ᵐ V ∂volume, Tendsto (fun n => ∫ W, kernel (a n) (V-W) * g W) atTop (𝓝 (g V)) ∧
      Tendsto (fun n => ∫ W, kernel (a n) (V-W) * |g W - g V|) atTop (𝓝 0) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hg] with V hV
  have ht' : Tendsto (fun n => 1 / a n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => one_div_pos.mpr (ha n)⟩
  have h := (hV.comp (Besicovitch.tendsto_filterAt volume V)).comp ht'
  simp only at h
  refine ⟨kernel_limit ha V hg h,kernel_limit ha V ?_ ?_⟩
  · intro X
    obtain ⟨s,hs,hi⟩ := (hg.sub (locallyIntegrable_const (g V))) X
    exact ⟨s,hs,hi.norm⟩
  · simpa only [sub_zero,Real.norm_eq_abs,abs_abs] using h

end KacRound

theorem roundMollify_ae_tendsto (hg : LocallyIntegrable g volume) :
    ∀ᵐ V ∂volume, Tendsto (fun n => roundMollify n g V) atTop (𝓝 (g V)) :=
  (KacRound.approximate (a := fun n => (n : ℝ) + 1) (fun _ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat hg).mono fun _ h => h.1

theorem roundMajor_oscillation_ae (hg : LocallyIntegrable g volume) :
    ∀ᵐ V ∂volume, Tendsto (fun n => ∫ W, roundMajor n (V-W) * |g W - g V|) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 1 / (((n : ℝ) + 1) / 2)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 : ℝ)
    rw [zero_mul] at h
    exact h.congr (fun n => by field_simp)
  exact (KacRound.approximate (a := fun n => ((n : ℝ) + 1) / 2) (fun _ => by positivity)
    ht hg).mono fun _ h => h.2

end FengWangKac
