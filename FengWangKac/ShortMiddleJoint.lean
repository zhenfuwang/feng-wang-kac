import FengWangKac.ShortMiddleContinuity

/-!
# Expectations with two time variables

A bounded observable that is continuous in the second time variable at
each configuration has a jointly continuous expectation. The argument
uses the common integrable majorant for the first time variable.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac.ShortMiddle.ParticlePath

variable {N : ℕ} {L T K : ℝ} {D : ℝ → Configuration N → ℝ}

theorem continuous_rectangle (h : ParticlePath L D) (hT : 0 ≤ T)
    {S : Set ℝ} {φ : ℝ → Configuration N → ℝ}
    (hm : ∀ θ ∈ S, Measurable (φ θ)) (hb : ∀ θ ∈ S, ∀ V, ‖φ θ V‖ ≤ K)
    (hc : ∀ V, ContinuousOn (fun θ => φ θ V) S) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ V, φ p.2 V * D p.1 V) (Icc 0 T ×ˢ S) := by
  let W := majorant (N := N) L
  have hi := majorant_integrable (N := N) h.pos
  have hj (θ) (hθ : θ ∈ S) : Integrable (fun V => φ θ V * W V) :=
    hi.bdd_mul (hm θ hθ).aestronglyMeasurable ⟨K,hb θ hθ⟩
  rintro ⟨r,θ⟩ ⟨hr,hθ⟩
  let J (x : ℝ) := ∫ V, ‖φ x V - φ θ V‖ * W V
  have hd : ContinuousOn J S := by
    refine continuousOn_of_dominated
      (fun x hx => ((hm x hx).sub (hm θ hθ)).norm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      ?_ (hi.const_mul (K+K)) (ae_of_all _ fun V => ?_)
    · intro x hx
      filter_upwards with V
      have hv := (majorant_pos h.pos V).le
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hv)]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add (hb x hx _) (hb θ hθ _))) hv
    · exact ((hc V).sub continuousOn_const).norm.mul continuousOn_const
  have h₁ : ContinuousOn (fun p : ℝ × ℝ => J p.2) (Icc 0 T ×ˢ S) :=
    hd.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have h₂ : ContinuousOn (fun p : ℝ × ℝ => ∫ V, φ θ V * D p.1 V) (Icc 0 T ×ˢ S) :=
    (h.continuous_expectation hT (hj θ hθ)).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hzero : J θ = 0 := by simp [J]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hx : (r,θ) ∈ Icc 0 T ×ˢ S := ⟨hr,hθ⟩
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp (h₁ _ hx).tendsto _ (half_pos hε),
    Metric.tendsto_nhds.mp (h₂ _ hx).tendsto _ (half_pos hε)] with p hp ha hb'
  change dist (J p.2) (J θ) < ε/2 at ha
  rw [hzero,Real.dist_eq,sub_zero] at ha
  have he := (h.dist_le (hj _ hp.2) (hj θ hθ) _ hp.1.1).trans_lt ((le_abs_self _).trans_lt ha)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add he hb').trans_eq (add_halves _))

end FengWangKac.ShortMiddle.ParticlePath
