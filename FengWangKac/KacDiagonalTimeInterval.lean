import FengWangKac.KacDiagonalTimeSpatial
import FengWangKac.KacDiagonalFatou

/-!
# The particle entropy inequality on a bounded time interval

For each cutoff index the local entropy identity determines the time
integral of the corrected cost. Fatou in time and then in space yields
spatial integrability on almost every time slice. Spatial convergence
now identifies the limit of the integrated rates, and a final application
of Fatou gives the time inequality.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.KacDiagonal

variable {N : ℕ} {ψ : ℝ → ℝ} {F : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N} {d C r t : ℝ}

theorem local_integrable (h : LocalKacEntropyLaw F A) (hc : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hr : 0 ≤ r) (t : ℝ) :
    ∀ᵐ s ∂volume.restrict (Ioc r t), ∀ n,
      Integrable (localEntropyCost (localEntropyWeight ψ n) (F s) (A s)) := by
  apply ae_all_iff.mpr
  intro n
  have ht := h _ (localEntropyWeight_smooth hc n) (localEntropyWeight_compact hk n)
    (localEntropyWeight_distinct ψ n)
  exact ae_restrict_of_ae_restrict_of_subset (fun _ hs => hr.trans_lt hs.1) ht.1

/-- The integral of the time-independent correction is its spatial
integral multiplied by the length of the time interval. -/
theorem adjusted_time (h : LocalKacEntropyLaw F A) (hc : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hr : 0 ≤ r) (hrt : r ≤ t)
    (hir : Integrable (fun V => F r V * log (F r V)))
    (hit : Integrable (fun V => F t V * log (F t V))) (M : ℝ) :
    (∀ n, Integrable (fun s => ∫ V, adjusted ψ M n (F s) (A s) V)
      (volume.restrict (Ioc r t))) ∧
    Tendsto (fun n => ∫ s in Ioc r t, ∫ V, adjusted ψ M n (F s) (A s) V)
      atTop (𝓝 (weightedEntropy ψ (F r) - weightedEntropy ψ (F t))) := by
  let μ := volume.restrict (Ioc r t)
  let Z := fun n s => ∫ V, adjusted ψ M n (F s) (A s) V
  let J := fun n s => ∫ V, localEntropyCost (localEntropyWeight ψ n) (F s) (A s) V
  let b := fun n => ∫ V : Configuration N, correction ψ M n V
  have he (n : ℕ) : Z n =ᵐ[μ] fun s => J n s / N + b n := by
    filter_upwards [local_integrable h hc hk hr t] with s hs
    exact integral_adjusted hk (hs n) M
  have hj (n : ℕ) : Integrable (J n) μ ∧ (∫ s, J n s ∂μ) =
      localEntropy (localEntropyWeight ψ n) (F r) - localEntropy (localEntropyWeight ψ n) (F t) := by
    have ht := (h _ (localEntropyWeight_smooth hc n) (localEntropyWeight_compact hk n)
      (localEntropyWeight_distinct ψ n)).2 r t hr hrt
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrt,intervalIntegral.integral_of_le hrt] at ht
    exact ht
  have hi (n : ℕ) : Integrable (fun _ => b n) μ :=
    integrableOn_const (by simp [Real.volume_Ioc])
  refine ⟨fun n => ((((hj n).1.div_const (N : ℝ)).add'' (hi n)).congr (he n).symm),?_⟩
  have hept := (endpoint_limit hc hb hir).sub (endpoint_limit hc hb hit)
  have hlim := hept.add ((correction_limit (N := N) hk M).const_mul (μ.real univ))
  rw [mul_zero,add_zero] at hlim
  refine hlim.congr ?_
  intro n
  change _ = ∫ s, Z n s ∂μ
  rw [integral_congr_ae (he n),integral_add ((hj n).1.div_const (N : ℝ)) (hi n),
    integral_div,(hj n).2,sub_div,integral_const,smul_eq_mul]

/-- Only compact bounds on the density, uniform in time, are needed
for this energy multiplier. -/
theorem interval (h : LocalKacEntropyLaw F A) (hN : 0 < N)
    (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hd : 0 < d)
    (he : ∀ s, 0 ≤ s → ∀ᵐ V ∂volume,
      V ∈ tsupport (ψ ∘ energy) → d ≤ F s V ∧ F s V ≤ C)
    (hr : 0 ≤ r) (hrt : r ≤ t)
    (hir : Integrable (fun V => F r V * log (F r V)))
    (hit : Integrable (fun V => F t V * log (F t V))) :
    (∀ᵐ s ∂volume.restrict (Ioc r t),
      Integrable (fun V => ψ (energy V) * dissipationDensity (F s) (A s) V)) ∧
    IntervalIntegrable (fun s => weightedLoss ψ (F s) (A s)) volume r t ∧
    weightedEntropy ψ (F t) ≤ weightedEntropy ψ (F r) -
      ∫ s in r..t, weightedLoss ψ (F s) (A s) := by
  let μ := volume.restrict (Ioc r t)
  let M := localEntropyYoungConstant d C
  let X := fun n s => adjusted ψ M n (F s) (A s)
  let Z := fun n s => ∫ V, X n s V
  obtain ⟨hi,hl⟩ := adjusted_time h hc hk hb hr hrt hir hit M
  have hz (n : ℕ) : 0 ≤ᵐ[μ] Z n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact integral_nonneg_of_ae (adjusted_nonneg hN hc hb hd (he s (hr.trans hs.1.le)) (A s) n)
  have hlim := ae_finite_liminf (X := Z) hi hz hl
  have hsp : ∀ᵐ s ∂μ, Integrable
      (fun V => ψ (energy V) * dissipationDensity (F s) (A s) V) := by
    filter_upwards [hlim,local_integrable h hc hk hr t,ae_restrict_mem measurableSet_Ioc]
      with s hs hj hst
    exact (fatou_limit (X := fun n => X n s)
      (fun n => adjusted_int hk (hj n) M)
      (adjusted_nonneg hN hc hb hd (he s (hr.trans hst.1.le)) (A s))
      (adjusted_ae_limit hc M (F s) (A s)) hs).1
  have hpt : ∀ᵐ s ∂μ, Tendsto (fun n => Z n s) atTop (𝓝 (weightedLoss ψ (F s) (A s))) := by
    filter_upwards [hsp,local_integrable h hc hk hr t,ae_restrict_mem measurableSet_Ioc]
      with s hs hj hst
    exact adjusted_integral_limit hN hc hk hb hd (he s (hr.trans hst.1.le)) hs hj M
  obtain ⟨hY,hYb⟩ := time_limit (X := Z) hi hz hpt hl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrt,intervalIntegral.integral_of_le hrt]
  exact ⟨hsp,hY,le_sub_comm.mp hYb⟩

end FengWangKac.KacDiagonal
