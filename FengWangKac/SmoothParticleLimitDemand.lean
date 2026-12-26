import FengWangKac.SmoothParticleLimitBasic

/-!
# Continuity of the localized entropy expression

Writing relative entropy as the difference of the continuous function
x log x and the tensor logarithm times x includes the zero set. This
gives a bounded continuous integrand on the common compact support.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology

namespace FengWangKac.SmoothParticle

variable {N : ℕ} {S : Set (Configuration N)} {A : ℝ} {f : Velocity → ℝ}
  {g : ℕ → Configuration N → ℝ} {u : Configuration N → ℝ}

theorem BoundedLimit.entropy_tendsto (h : BoundedLimit S A g u) (hS : IsCompact S)
    (hp : ∀ v, 0 < f v) (hf : Continuous f) :
    Tendsto (fun n => normalizedEntropy (g n) (tensorDensity f)) atTop
      (𝓝 (normalizedEntropy u (tensorDensity f))) := by
  let H (z : ℝ × Configuration N) := z.1 * log z.1 - z.1 * log (tensorDensity f z.2)
  have ht : Continuous (tensorDensity (N := N) f) := by unfold tensorDensity; fun_prop
  have hc : Continuous H := (continuous_mul_log.comp continuous_fst).sub
    (continuous_fst.mul ((ht.log fun V => (tensorDensity_pos hp V).ne').comp continuous_snd))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 A ×ˢ S))
  have he (q : Configuration N → ℝ) (hs : Function.support q ⊆ S) :
      normalizedEntropy q (tensorDensity f) = (N : ℝ)⁻¹ * ∫ V in S, H (q V,V) := by
    have hq : entropyDensity q (tensorDensity f) = fun V => H (q V,V) := by
      funext V
      by_cases hz : q V = 0
      · simp [entropyDensity,H,hz]
      rw [entropyDensity,log_div hz (tensorDensity_pos hp V).ne',mul_sub]
    rw [normalizedEntropy,hq]
    congr 1
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro V hv
    have hz : q V = 0 := by_contra fun hq' => hv (hs hq')
    simp [H,hz]
  simp_rw [he u h.support_limit,fun n => he (g n) (h.support n)]
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun n => (hc.measurable.comp_aemeasurable
      ((h.measurable n).restrict.prodMk aemeasurable_id)).aestronglyMeasurable)
    ?_ (integrableOn_const hS.measure_ne_top) ?_
  · filter_upwards [h.bound] with n hn
    filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem hS.measurableSet] with V hv hV
    exact hB (g n V,V) ⟨hv,hV⟩
  · filter_upwards [ae_restrict_of_ae h.converges] with V hv
    exact (hc.tendsto _).comp (hv.prodMk_nhds tendsto_const_nhds)

/-- The two cutoff and density factors are allowed to vary simultaneously. -/
theorem demand_tendsto (C c R : ℝ) (hS : IsCompact S)
    (hp : ∀ v, 0 < f v) (hf : Continuous f)
    (hl : IntegrableOn (logTestDensity f (fun _ => 1)) S)
    {χ : ℕ → Configuration N → ℝ} {η : Configuration N → ℝ}
    (h : BoundedLimit S A (fun n V => χ n V * g n V) (fun V => η V * u V))
    (hm : 0 < mass η u) :
    Tendsto (fun n => demand f C c R (χ n) (g n)) atTop (𝓝 (demand f C c R η u)) ∧
      ∀ᶠ n in atTop, 0 < mass (χ n) (g n) := by
  have ht := h.mass_tendsto hS
  have hn := h.normalized hS hm
  refine ⟨?_, ht.eventually (lt_mem_nhds hm)⟩
  exact ht.mul (((hn.logTest_tendsto hl).neg.sub
    (((hn.entropy_tendsto hS hp hf).add_const (1 / (N : ℝ))).const_mul (C * R))).sub_const
      (C * exp (-c * R ^ 2)))

end FengWangKac.SmoothParticle
