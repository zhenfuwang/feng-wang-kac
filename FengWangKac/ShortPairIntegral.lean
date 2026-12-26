import FengWangKac.ShortPairAggregate
import FengWangKac.ShortPairSmooth

/-!
# The integrated generator estimate on the high branch

The squared-score term keeps its arbitrarily small coefficient. The
remaining error carries N times the exponential tail bound and one
inverse power of the heat time. The constant depends only on the
chosen coefficient, the heat time horizon and the initial Gaussian bound.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.ShortPair

variable {N : ℕ} {f : Velocity → ℝ} {D : Configuration N → ℝ}
  {G L s : ℝ}

theorem Data.budget_coordinate (h : Data f G) (hs : 0 < s)
    (hi : Integrable D) (i : Fin N) : Integrable (fun V => budget f s (V i) * D V) := by
  refine hi.bdd_mul ((h.budget_continuous hs).comp
    (continuous_apply i)).aestronglyMeasurable ⟨G^2,fun V => ?_⟩
  change ‖budget f s (V i)‖ ≤ G^2
  rw [Real.norm_of_nonneg (budget_nonneg f hs _)]
  exact h.budget_le hs _

private theorem integrated_bound {B c T : ℝ} (h : Data f G) (hn : 0 < N)
    (hc : 0 < c) (hs : 0 < s) (ht : s ≤ T) (hi : Integrable D)
    (hp : ∀ᵐ V ∂volume, 0 ≤ D V)
    (hw : Integrable (fun V => totalWeight V * D V))
    (hw' : (∫ V, totalWeight V * D V) ≤ B * (N:ℝ)^2 * exp (-2 * (N:ℝ))) :
    Integrable (fun V => kacGenerator (test f s) V * D V) ∧
    |∫ V, kacGenerator (test f s) V * D V| ≤
      c * (∑ i, ∫ V, budget f s (V i) * D V) +
        (pairConstant T c * B) / s * N * exp (-2 * (N:ℝ)) := by
  let C := pairConstant T c
  have hC : 0 < C := pairConstant_pos (hs.trans_le ht) hc
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  let b (V : Configuration N) := ∑ i, budget f s (V i) * D V
  have ib : Integrable b := integrable_finset_sum _ fun i _ => h.budget_coordinate hs hi i
  let Y (V : Configuration N) := c * b V + (C / s / N) * (totalWeight V * D V)
  have iY : Integrable Y := (ib.const_mul c).add (hw.const_mul _)
  have hY : ∀ᵐ V ∂volume, ‖kacGenerator (test f s) V * D V‖ ≤ Y V := by
    filter_upwards [hp] with V hv
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hv]
    refine (mul_le_mul_of_nonneg_right (h.generator_bound hn hc hs ht V) hv).trans_eq ?_
    unfold Y b C
    rw [← sum_mul]
    ring
  refine ⟨iY.mono' ((measurable_generator (h.test_smooth hs)).mul
    hi.aestronglyMeasurable) hY,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le iY hY).trans ?_
  unfold Y
  rw [integral_add (ib.const_mul c) (hw.const_mul _),integral_const_mul,
    integral_const_mul,show (∫ V, b V) = _ from integral_finset_sum _
      (fun i _ => h.budget_coordinate hs hi i)]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hw'
    (by positivity : 0 ≤ C / s / N)).trans_eq ?_)
  unfold C
  field_simp

/-- The generator is spatially integrable and its negative expectation
is controlled by the one-particle heat averages of the weighted score. -/
theorem integrated_generator (c T : ℝ) {L : ℝ} (hc : 0 < c) (hT : 0 < T) (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ {s : ℝ}, 0 < s → s ≤ T →
      ∀ {f : Velocity → ℝ} {G H : ℝ}, Differentiable ℝ (logDensity f) → FluxBounds f G H →
      ∀ {D : Configuration N → ℝ}, ShortTail.Dominated L D → Integrable D →
        Integrable (fun V => kacGenerator (test f s) V * D V) ∧
        -(∫ V, kacGenerator (test f s) V * D V) ≤
          c * (∑ i, ∫ V, budget f s (V i) * D V) + C / s * N * exp (-2 * (N:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := totalWeight_moment hL
  refine ⟨_,mul_pos (pairConstant_pos hT hc) hB,?_⟩
  intro N hn s hs ht f G H hd hf D hD hi
  obtain ⟨hw,hw'⟩ := hb hD hi
  obtain ⟨hg,he⟩ := integrated_bound (of_flux hd hf) hn hc hs ht hi
    (hD.mono fun _ h => h.1) hw hw'
  exact ⟨hg,(neg_le_abs _).trans he⟩

end FengWangKac.ShortPair
