import FengWangKac.KacProcessSimple

/-! # Passage to bounded limits in two nested expectations -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {s t c B C : ℝ} {u v u' v' H : Ω → ℝ} {d e : ℝ → Ω → ℝ}
variable {A : Set Ω}

def Weighted (Q : Measure Ω) (s t : ℝ) (u v : Ω → ℝ) (d : ℝ → Ω → ℝ) (H : Ω → ℝ) :=
  Balance Q s t (fun x => u x * H x) (fun x => v x * H x) (fun r x => d r x * H x)

namespace Weighted

variable {f : ℕ → Ω → ℝ}

private theorem mean (hb : ∀ n x, |f n x| ≤ B)
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (H x))) (hi : Integrable u Q)
    (hm : ∀ n, Integrable (fun x => u x * f n x) Q) :
    Integrable (fun x => u x * H x) Q ∧
    Tendsto (fun n => ∫ x, u x * f n x ∂Q) atTop (𝓝 (∫ x, u x * H x ∂Q)) := by
  have hm' := fun n => (hm n).aestronglyMeasurable
  have hd (n) : ∀ᵐ x ∂Q, ‖u x * f n x‖ ≤ ‖u x‖ * B := by
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs (f n x)]
    exact mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _)
  have ht : ∀ᵐ x ∂Q, Tendsto (fun n => u x * f n x) atTop (𝓝 (u x * H x)) :=
    ae_of_all _ fun x => (hl x).const_mul _
  refine ⟨(hi.norm.mul_const B).mono' (aestronglyMeasurable_of_tendsto_ae atTop hm' ht) ?_,
    tendsto_integral_of_dominated_convergence _ hm' (hi.norm.mul_const B) hd ht⟩
  filter_upwards [ht,ae_all_iff.mpr hd] with x hx hx'
  exact le_of_tendsto hx.norm (Eventually.of_forall hx')

theorem limit (h : Balance Q s t u v d) (hst : s ≤ t)
    (hd : ∀ r ∈ Icc s t, (∫ x, ‖d r x‖ ∂Q) ≤ C) (hf : ∀ n, Weighted Q s t u v d (f n))
    (hb : ∀ n x, |f n x| ≤ B) (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (H x))) :
    Weighted Q s t u v d H := by
  unfold Weighted at hf ⊢
  obtain ⟨iu,hu⟩ := mean hb hl h.initial fun n => (hf n).initial
  obtain ⟨iv,hv⟩ := mean hb hl h.final fun n => (hf n).final
  have he (r) (hr : r ∈ Icc s t) :=
    mean hb hl (h.rate r hr) (fun n => (hf n).rate r hr)
  let G := fun n r => ∫ x, d r x * f n x ∂Q
  let g := fun r => ∫ x, d r x * H x ∂Q
  let m := volume.restrict (Ioc s t)
  have hg (n) : AEStronglyMeasurable (G n) m :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp (hf n).time).aestronglyMeasurable
  have ha : ∀ᵐ r ∂m, Tendsto (fun n => G n r) atTop (𝓝 (g r)) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => (he r (Ioc_subset_Icc_self hr)).2
  have hi : Integrable (fun _ => C * |B|) m := integrableOn_const (by simp [Real.volume_Ioc])
  have hG (n) : ∀ᵐ r ∂m, ‖G n r‖ ≤ C * |B| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' := Ioc_subset_Icc_self hr
    refine (norm_integral_le_of_norm_le ((h.rate r hr').norm.mul_const |B|) ?_).trans ?_
    · filter_upwards with x
      rw [norm_mul,Real.norm_eq_abs (f n x)]
      exact mul_le_mul_of_nonneg_left ((hb n x).trans (le_abs_self _)) (norm_nonneg _)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hd r hr') (abs_nonneg _)
  refine ⟨iu,iv,fun r hr => (he r hr).1,?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    refine hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hg ha) ?_
    filter_upwards [ha,ae_all_iff.mpr hG] with r hr hr'
    exact le_of_tendsto hr.norm (Eventually.of_forall hr')
  · rw [intervalIntegral.integral_of_le hst]
    have ht := tendsto_integral_of_dominated_convergence _ hg hi hG ha
    refine tendsto_nhds_unique hv ((hu.add ht).congr ?_)
    intro n
    simpa only [intervalIntegral.integral_of_le hst] using (hf n).eq.symm

end Weighted

end FengWangKac.KacProcess
