import FengWangKac.KacDualDense

/-!
# Extending convergence from smooth to continuous compact tests

Uniform approximation by the particle mollifier transfers convergence
of weak observables using only the probability normalization.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {φ ψ F : Configuration N → ℝ}

theorem smooth_approx (hc : Continuous φ) (hk : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Configuration N → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ V, |φ V - ψ V| ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hc) ε hε
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).exists
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hk
  refine ⟨particleMollify n φ,particleMollify_smooth hi.locallyIntegrable n,
    particleMollify_compact hk n,fun V => ?_⟩
  have h₁ := Integrable.of_integral_ne_zero ((particleBump_shift_mass n V).trans_ne one_ne_zero)
  have h₂ : Integrable (fun W => particleBump n (V-W) * φ W) :=
    particleMollify_integrand hi.locallyIntegrable n V
  have he : φ V - particleMollify n φ V = ∫ W, particleBump n (V-W) * (φ V - φ W) := by
    simp only [mul_sub]
    rw [integral_sub (h₁.mul_const _) h₂,integral_mul_const,particleBump_shift_mass,one_mul]
    rfl
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h₁.mul_const ε) ?_).trans_eq ?_
  · filter_upwards with W
    by_cases hz : particleBump n (V - W) = 0
    · simp [hz]
    have hs : V - W ∈ Function.support (particleBump n) := hz
    rw [particleBump_support, Metric.mem_ball, dist_zero_right,← dist_eq_norm] at hs
    have hw := hd (hs.trans hn)
    rw [Real.dist_eq] at hw
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (particleBump_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hw.le (particleBump_nonneg _ _)
  · rw [integral_mul_const,particleBump_shift_mass,one_mul]

private theorem error_le (hn : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V, F V) = 1)
    (hc : Continuous φ) (hk : HasCompactSupport φ) (hd : Continuous ψ) (hl : HasCompactSupport ψ)
    {ε : ℝ} (he : ∀ V, |φ V - ψ V| ≤ ε) :
    dist (∫ V, φ V * F V) (∫ V, ψ V * F V) ≤ ε := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  rw [dist_eq_norm,← integral_sub
    (hi.bdd_mul hc.aestronglyMeasurable (hk.exists_bound_of_continuous hc))
    (hi.bdd_mul hd.aestronglyMeasurable (hl.exists_bound_of_continuous hd))]
  refine (norm_integral_le_of_norm_le (hi.const_mul ε) ?_).trans_eq ?_
  · filter_upwards [hn] with V hV
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hV]
    exact mul_le_mul_of_nonneg_right (he V) hV
  · rw [integral_const_mul,hm,mul_one]

theorem continuous_test_limit {ι : Type*} {l : Filter ι} {G : ι → Configuration N → ℝ}
    (hn : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V, F V) = 1)
    (hg : ∀ᶠ n in l, (∀ᵐ V ∂volume, 0 ≤ G n V) ∧ (∫ V, G n V) = 1)
    (hw : ∀ ψ : Configuration N → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫ V, ψ V * G n V) l (𝓝 (∫ V, ψ V * F V)))
    (hc : Continuous φ) (hk : HasCompactSupport φ) :
    Tendsto (fun n => ∫ V, φ V * G n V) l (𝓝 (∫ V, φ V * F V)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨ψ,hd,hl,he⟩ := smooth_approx hc hk hp
  filter_upwards [hg,Metric.tendsto_nhds.mp (hw ψ hd hl) _ hp] with n hG h
  have ha := error_le hG.1 hG.2 hc hk hd.continuous hl he
  have hb := error_le hn hm hc hk hd.continuous hl he
  rw [dist_comm] at hb
  exact lt_of_le_of_lt (dist_triangle4 _ (∫ V, ψ V * G n V) (∫ V, ψ V * F V) _)
    (by linarith only [ha,hb,h])

end FengWangKac.KacFisherPropagation
