import FengWangKac.SharpPowerArea

/-!
# Spatial integrability on the common compact set
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

variable {N : ℕ} {F G w : Configuration N → ℝ}
  {A U : Configuration N → Configuration N} {p v M a D B : ℝ}
  {K : Set (Configuration N)} {χ : Configuration N → ℝ}

structure Spatial (F G : Configuration N → ℝ) (A U : Configuration N → Configuration N)
    (w : Configuration N → ℝ) (K : Set (Configuration N)) (D a M : ℝ) : Prop where
  density : ∀ᵐ V ∂volume, 0 < F V
  field : AEMeasurable A volume
  power : ∀ p, AEMeasurable (powerDensity F G p) volume
  bound : ∀ p ∈ Icc (1:ℝ) 2, ∀ v : ℝ, ‖v‖ ≤ D →
    ∀ᵐ V ∂volume.restrict K, Point F G U w p v M V
  major_integrable : IntegrableOn (major M A) K
  major_bound : (∫ V in K, major M A V) ≤ budget K a M F A
  cost : ∀ p ∈ Icc (1:ℝ) 2, IntegrableOn (costDensity F G A U p) K
  defect : ∀ p ∈ Icc (1:ℝ) 2, IntegrableOn (defectDensity F G A U w p) K
  rate : ∀ p ∈ Icc (1:ℝ) 2, ∀ v : ℝ, ‖v‖ ≤ D →
    IntegrableOn (powerRateDensity F G (A - U) U w p v) K
  forcing : ∀ p ∈ Icc (1:ℝ) 2, ∀ v : ℝ, ‖v‖ ≤ D →
    IntegrableOn (fun V => source 1 (F V) (G V) p v (w V)) K

set_option maxHeartbeats 500000 in
theorem spatial_ae {F G w : ℝ → Configuration N → ℝ}
    {A U : ℝ → Configuration N → Configuration N} {l L T : ℝ}
    (hF : Input F A l L T) (hG : PowerReference G U w T) (hD : 0 ≤ D)
    (ha : Area F G U w T K D a M) (hn : 0 < N) (hK : IsCompact K)
    (hi : ∀ᵐ s ∂volume.restrict (Ioc 0 T), Integrable (dissipationDensity (F s) (A s))) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), Spatial (F s) (G s) (A s) (U s) (w s) K D a M := by
  obtain ⟨_,_,hw⟩ := hF.score
  filter_upwards [hi,hw,ae_restrict_mem measurableSet_Ioc] with s hi' hw' hs
  have hs' := Ioc_subset_Icc_self hs
  have hf := hF.envelope _ hs'
  obtain ⟨hm,hb⟩ := area_major ha hn hK hs' hf hw'.1 hi'
  have h₁ := hf.integrable.aemeasurable
  have h₂ := (hG.space s hs').aemeasurable (μ := volume)
  have h₃ := (hG.rate s hs).aemeasurable (μ := volume)
  have hu : AEMeasurable (U s) volume := by
    have he : U s = fun V i => (G s V)⁻¹ • particleGradient (G s) i V := by
      funext V i
      rw [hG.gradient s hs,inv_smul_smul₀ (hG.pos _ hs' V).ne']
    rw [he]
    exact aemeasurable_pi_lambda _ fun i =>
      h₂.inv.smul (contDiff_particleGradient (hG.smooth _ hs) i).continuous.aemeasurable
  have hp (p : ℝ) : AEMeasurable (powerDensity (F s) (G s) p) volume :=
    h₂.mul ((h₁.div h₂).pow_const p)
  have hx := hf.score_measurable hw'.1
  have hz (p : ℝ) : AEMeasurable (fun V => p • (A s V - U s V)) volume :=
    aemeasurable_const.smul (hx.sub hu)
  have hj (p : ℝ) : AEMeasurable (fun V => collisionForm V (p • (A s V - U s V))) volume := by
    refine (mixed_measurable (hz p) (hz p)).congr ?_
    filter_upwards with V
    simp only [KacEntropyYoung.mixed,collisionForm,pairCost,Finset.filter_lt_eq_Ioi]
  have hd (p : ℝ) : AEMeasurable (powerDefect (A s - U s) (U s) (w s) p) volume :=
    ((mixed_measurable (hz p) hu).add h₃).neg
  have he (p : ℝ) (hr : p ∈ Icc 1 2) := ha.bound s hs p hr 0 (by simpa using hD)
  refine ⟨hf.pos,hx,hp,ha.bound _ hs,hm,hb,?_,?_,?_,?_⟩
  · intro p hr
    exact hm.mono' ((hj p).mul (hp p)).aestronglyMeasurable.restrict
      ((he _ hr).mono fun _ h => h.cost (A s))
  · intro p hr
    exact hm.mono' ((hd p).mul (hp p)).aestronglyMeasurable.restrict
      ((he _ hr).mono fun _ h => h.defect (A s))
  · intro p hr v hv
    have hr' : AEMeasurable (powerRateDensity (F s) (G s) (A s - U s) (U s) (w s) p v)
        volume := ((aemeasurable_const.mul ((aemeasurable_const.mul (hj p)).add (hd p))).add
          (aemeasurable_const.mul (h₁.div h₂).log)).mul (hp p)
    exact hm.mono' hr'.aestronglyMeasurable.restrict
      ((ha.bound _ hs p hr v hv).mono fun _ h => h.rate_bound (A s))
  · intro p hr v hv
    have hs'' : AEMeasurable (fun V => source 1 (F s V) (G s V) p v (w s V)) volume :=
      (aemeasurable_const.mul (hp p)).mul ((aemeasurable_const.mul (h₁.div h₂).log).sub
        (aemeasurable_const.mul h₃))
    exact (integrableOn_const (C := M) hK.measure_ne_top).mono' hs''.aestronglyMeasurable.restrict
      ((ha.bound _ hs p hr v hv).mono fun _ h => h.source)

theorem Spatial.production_measurable (h : Spatial F G A U w K D a M)
    (hp : p ∈ Icc 1 2) (hv : ‖v‖ ≤ D) (hχ : ContDiff ℝ ∞ χ) :
    AEStronglyMeasurable (production χ F G A U w p v) (volume.restrict K) := by
  have hx : AEMeasurable (fun V i => particleGradient χ i V) volume :=
    aemeasurable_pi_lambda _ fun i => (contDiff_particleGradient hχ i).continuous.aemeasurable
  exact (hχ.continuous.aestronglyMeasurable.mul (h.rate p hp v hv).aestronglyMeasurable).sub
    (((aemeasurable_const.mul (h.power p)).mul (mixed_measurable hx h.field)).aestronglyMeasurable.restrict)

end FengWangKac.Sharp.PowerLocal
