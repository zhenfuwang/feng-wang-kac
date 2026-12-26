import FengWangKac.MarginalSequence

/-!
# Propagation of chaos on the full time half-line

The quantitative estimates of Theorem 1.5 imply uniform convergence
of the relative entropy per particle and of each fixed marginal in
L¹. In particular the marginal probability measures converge weakly.
-/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology

namespace FengWangKac

variable {F : ∀ n, ℝ → Configuration n → ℝ} {f : ℝ → Velocity → ℝ} {K D d : ℝ}

structure ChaosLimits (F : ∀ n, ℝ → Configuration n → ℝ)
    (f : ℝ → Velocity → ℝ) : Prop where
  entropy : TendstoUniformlyOn
    (fun n t => normalizedEntropy (F n t) (tensorDensity (f t))) (fun _ => 0) atTop (Ici 0)
  strong : ∀ k : ℕ, 0 < k → TendstoUniformlyOn (fun n t =>
    ∫ V, |marginalSequence (fun n => F n t) (f t) k n V - tensorDensity (f t) V|)
      (fun _ => 0) atTop (Ici 0)
  probability : ∀ t, 0 ≤ t → ProbabilityFamily (fun n => F n t)
  positive : ∀ t, 0 ≤ t → PositiveDensity (f t)
  weak : ∀ t, ∀ ht : 0 ≤ t, WeakChaos (probability t ht) (positive t ht)

theorem OriginalRates.limits (hr : ∀ n, 0 < n → OriginalRates K D d f (F n))
    (hd : 0 < d) (hf : ∀ t, 0 ≤ t → PositiveDensity (f t)) : ChaosLimits F f := by
  have hp : ∀ t, 0 ≤ t → ProbabilityFamily (fun n => F n t) := by
    intro t ht n hn
    exact ⟨((hr n hn).entropy_pair t ht).nonneg,((hr n hn).entropy_pair t ht).mass⟩
  have hstrong (k : ℕ) (hk : 0 < k) : TendstoUniformlyOn (fun n t =>
      ∫ V, |marginalSequence (fun n => F n t) (f t) k n V - tensorDensity (f t) V|)
        (fun _ => 0) atTop (Ici 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop k,
      (uniformRate_tendsto_zero (D * √(k : ℝ)) hd).eventually_lt_const hε] with n hn hsmall
    intro t ht
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _),
      marginalSequence,dif_pos hn]
    exact lt_of_le_of_lt (((hr n (hk.trans_le hn)).pointwise t ht).2 hk hn) hsmall
  refine ⟨?_,hstrong,hp,hf,?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop 0,
      (uniformRate_tendsto_zero D hd).eventually_lt_const hε] with n hn hsmall
    intro t ht
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ((hr n hn).entropy_pair t ht).entropy_nonneg]
    exact lt_of_le_of_lt ((hr n hn).pointwise t ht).1 hsmall
  intro t ht k hk
  have he (n : ℕ) : EntropyPair (marginalSequence (fun n => F n t) (f t) k n)
      (tensorDensity (f t)) := by
    unfold marginalSequence
    split_ifs with hn
    · exact ((hr n (hk.trans_le hn)).entropy_pair t ht).marginal (hf t ht) hn
    have hpos := tensorDensity_pos (N := k) (hf t ht).pos
    have hm := tensorDensity_mass_one (N := k) (hf t ht).mass
    refine ⟨ae_of_all _ fun V => (hpos V).le,ae_of_all _ hpos,hm,hm,?_⟩
    have hz : entropyDensity (tensorDensity (f t)) (tensorDensity (f t)) =
        (0 : Configuration k → ℝ) := by
      funext V
      simp [entropyDensity,div_self (hpos V).ne']
    rw [hz]
    exact integrable_zero _ _ _
  exact weak_of_density_distance he ((hstrong k hk).tendsto_at ht)

end FengWangKac
