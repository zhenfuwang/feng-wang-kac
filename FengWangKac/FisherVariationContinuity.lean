import FengWangKac.FisherVariationSpace
import FengWangKac.HessianTrace

/-!
# Fisher continuity through the initial time

Truncate the time parameter at a finite horizon so that the logarithmic
Hessian is uniformly bounded by a quadratic weight. The spatial finite
difference argument then gives score continuity up to time zero from
the continuity of the density alone.
-/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology

namespace FengWangKac.LocalLandauInputs

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}

theorem fisher_integrable_nonneg_time (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => ‖logGradient (u t) v‖ ^ 2 * u t v) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h.initial.fisher_int
  obtain ⟨l,hl,L,hL,_,_,hb⟩ := h.nearby t ht
  obtain ⟨hp,hf,_⟩ := hb t (mem_ball_self ht)
  exact FisherVariation.integrable (hp.fluxWeight hl hL) hf

private theorem finite_fisher_continuous (h : LocalLandauInputs a u) {T : ℝ} (hT : 0 < T) :
    ContinuousOn (fun s => ∫ v, ‖logGradient (u (min s T)) v‖ ^ 2 * u (min s T) v)
      (Ici 0) := by
  obtain ⟨l,hl,L,hL,G,H,hp,hb⟩ := h.profile T hT
  let f := fun s => u (min s T)
  have hm (s : ℝ) (hs : 0 ≤ s) : 0 ≤ min s T := le_min hs hT.le
  have hf (s : ℝ) (hs : 0 ≤ s) : GaussianProfile l L (f s) := hp _ (hm s hs) (min_le_right _ _)
  have hF (s : ℝ) (hs : 0 ≤ s) :
      FluxBounds (f s) (max G a.L₁) (max H a.L₂) := by
    have he {A B : ℝ} (h' : FluxBounds (f s) A B) (hA : A ≤ max G a.L₁)
        (hB : B ≤ max H a.L₂) : FluxBounds (f s) (max G a.L₁) (max H a.L₂) :=
      ⟨h'.gradient_nonneg.trans hA,h'.hessian_nonneg.trans hB,h'.diff,
        fun v => (h'.gradient v).trans (mul_le_mul_of_nonneg_right hA (bracket_pos v).le),
        fun v => (h'.hessian v).trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))⟩
    rcases hs.eq_or_lt with rfl | hs
    · refine he ?_ (le_max_right _ _) (le_max_right _ _)
      simpa only [f,min_eq_left hT.le] using h.initial.fluxBounds
    exact he (hb _ (lt_min hs hT) (min_le_right _ _)) (le_max_left _ _) (le_max_left _ _)
  have hd (s : ℝ) (hs : 0 ≤ s) : Differentiable ℝ (logDensity (f s)) := by
    rcases hs.eq_or_lt with rfl | hs
    · simpa only [f,min_eq_left hT.le] using h.initial.log_diff
    exact ((h.space _ (lt_min hs hT)).differentiable (by simp)).log
      fun v => ((hf s hs.le).pos v).ne'
  have hc : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) :=
    h.classical.choose_spec.continuous.comp
      ((continuous_fst.min continuous_const).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨hm z.1 hz.1,mem_univ _⟩)
  have hg := continuousOn_logGradient_of_hessian (fun s hs => (hf s hs).pos) hc hd
    (fun s hs => (hF s hs).diff) (fun s hs => (hF s hs).hessian)
  refine continuousOn_of_dominated
    (F := fun s v => ‖logGradient (f s) v‖ ^ 2 * f s v)
    (fun s hs => (h.fisher_integrable_nonneg_time _ (hm s hs)).aestronglyMeasurable)
    ?_ (integrable_entropyEnvelope hl ((max G a.L₁) ^ 2) L) ?_
  · intro s hs
    filter_upwards [(hf s hs).upper] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) ((hf s hs).pos v).le),
      entropyEnvelope,← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((hF s hs).gradient v) 2)
      hv ((hf s hs).pos v).le (sq_nonneg _)
  · filter_upwards with v
    have hv : ContinuousOn (fun s : ℝ => (s,v)) (Ici 0) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact ((hg.comp hv (fun _ hs => ⟨hs,mem_univ _⟩)).norm.pow 2).mul
      (hc.comp hv (fun _ hs => ⟨hs,mem_univ _⟩))

theorem fisher_continuous (h : LocalLandauInputs a u) :
    ContinuousOn (fun t => ∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) (Ici 0) := by
  intro t ht
  have ht₀ : 0 ≤ t := ht
  have hT : 0 < t+1 := by positivity
  have he := h.finite_fisher_continuous hT
  refine (he t ht).congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_one t))] with s hs
  simp only [min_eq_left hs.le]

end FengWangKac.LocalLandauInputs
