import FengWangKac.ItoChainSample

/-! # Chain rule for the phase of an absolutely continuous primitive -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

variable {f g : ℝ → ℝ}

theorem chord_limit {p q : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 a)) (hq : Tendsto q atTop (𝓝 a)) :
    Tendsto (fun n => chord (p n) (q n)) atTop (𝓝 (phase a * Complex.I)) := by
  rw [← chord_self]
  let z := fun w : ℝ × ℝ => chord w.1 w.2
  change Tendsto (z ∘ (fun n => (p n,q n))) atTop (𝓝 (z (a,a)))
  have h : Tendsto z (𝓝 (a,a)) (𝓝 (z (a,a))) := chord_continuous.tendsto _
  exact h.comp (hp.prodMk_nhds hq)

theorem slope_limit (hs : 0 ≤ s) (hr : r ∈ Icc s t) (hc : ContinuousOn f (Icc s t)) :
    Tendsto (fun n => incrementSlope f s t n r) atTop (𝓝 (phase (f r) * Complex.I)) := by
  obtain ⟨hl,hu⟩ := mesh_tendsto hs hr
  have hst := hr.1.trans hr.2
  refine chord_limit (p := fun n => f (left s t n r)) (q := fun n => f (right s t n r)) ?_ ?_
  · have hd : Tendsto (fun n => left s t n r) atTop (𝓝[Icc s t] r) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall (fun _ => clip_mem hst _)⟩
    exact (hc r hr).tendsto.comp hd
  have hd : Tendsto (fun n => right s t n r) atTop (𝓝[Icc s t] r) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,Eventually.of_forall (fun _ => clip_mem hst _)⟩
  exact (hc r hr).tendsto.comp hd

theorem phase_chain (hs : 0 ≤ s) (hst : s ≤ t) (hf : Measurable f)
    (hc : ContinuousOn f (Icc s t)) (hi : IntegrableOn g (Ioc s t))
    (he : ∀ a b, s ≤ a → a ≤ b → b ≤ t → f b - f a = ∫ r in Ioc a b, g r) :
    phase (f t) - phase (f s) =
      ∫ r in Ioc s t, phase (f r) * Complex.I * (g r : ℂ) := by
  have hq : Tendsto (fun n : ℕ => ∫ r in Ioc s t, incrementSlope f s t n r * (g r : ℂ))
      atTop (𝓝 (phase (f t) - phase (f s))) :=
    tendsto_const_nhds.congr (chain_sample hs hst hf hi he)
  refine tendsto_nhds_unique hq ?_
  refine tendsto_integral_of_dominated_convergence (fun r => ‖g r‖)
    (fun n => (slope_integrable hf hi n).integrable.aestronglyMeasurable) hi.integrable.norm ?_ ?_
  · intro n
    filter_upwards with r
    rw [norm_mul,Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_chord _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (slope_limit hs (Ioc_subset_Icc_self hr) hc).mul_const _

end FengWangKac.Ito
