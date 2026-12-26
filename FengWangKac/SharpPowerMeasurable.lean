import FengWangKac.SharpPowerLocal
import FengWangKac.DissipationReferenceLimit
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Measurability of time-integrated power dissipation

The absolute score need only be specified on each spatial slice.
Difference quotients give jointly measurable gradients of each
regularization and the reference, and the pointwise lower limit
yields a measurable representative of the dissipation integrand.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

variable {N : ℕ} {G F w : ℝ → Configuration N → ℝ}
  {A U : ℝ → Configuration N → Configuration N} {l L T : ℝ}
  {p v : ℝ → ℝ}

theorem gradient_measurable {X : Type*} [MeasurableSpace X]
    {f : X → Configuration N → ℝ} (hf : Measurable (Function.uncurry f))
    (hd : ∀ s, Differentiable ℝ (f s)) :
    Measurable (fun z : X × Configuration N => fun i => particleGradient (f z.1) i z.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  change Measurable (fun z : X × Configuration N => fun k => particleGradient (f z.1) i z.2 k)
  refine measurable_pi_lambda _ fun k => ?_
  let v := injectionAt i (EuclideanSpace.single k (1 : ℝ))
  let h := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hh : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  let g := fun n (z : X × Configuration N) =>
    (h n)⁻¹ • (f z.1 (z.2 + h n • v) - f z.1 z.2)
  have hm (n) : Measurable (g n) :=
    measurable_const.smul ((hf.comp (measurable_fst.prodMk
      (measurable_snd.add measurable_const))).sub hf)
  refine measurable_of_tendsto_metrizable' atTop hm (tendsto_pi_nhds.mpr ?_)
  intro z
  rw [particleGradient_apply (hd _ _)]
  exact (((hd z.1 z.2).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right).comp hh

theorem reference_joint (hG : PowerReference G U w T) :
    Measurable (fun z : Ioc (0:ℝ) T × Configuration N => G z.1 z.2) ∧
    Measurable (fun z : Ioc (0:ℝ) T × Configuration N => U z.1 z.2) := by
  let g := fun s : Ioc (0:ℝ) T => G s
  have hm : Measurable (Function.uncurry g) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun V => continuousOn_iff_continuous_restrict.mp ((hG.time V).mono Ioc_subset_Icc_self))
      (fun s => (hG.space _ (Ioc_subset_Icc_self s.2)).measurable)
  have hd (s : Ioc (0:ℝ) T) := (hG.smooth _ s.2).differentiable (by simp)
  refine ⟨hm,?_⟩
  convert gradient_measurable (f := fun s V => log (g s V)) hm.log (fun s => (hd s).log fun V =>
    (hG.pos _ (Ioc_subset_Icc_self s.2) V).ne') using 1
  funext z i
  have hx := (hG.pos _ (Ioc_subset_Icc_self z.1.2) z.2).ne'
  unfold g
  rw [particleGradient_log (hd _ _) hx i,hG.gradient _ z.1.2,inv_smul_smul₀ hx]

def regularized_loss (F G : ℝ → Configuration N → ℝ) (U : ℝ → Configuration N → Configuration N)
    (p : ℝ → ℝ) (n : ℕ) (s : ℝ) (V : Configuration N) :=
  collisionForm V (p s • ((fun i => particleGradient (fun W =>
    log (particleMollify n (F s) W)) i V) - U s V)) *
    powerDensity (particleMollify n (F s)) (G s) (p s) V

theorem regularized_joint (hT : 0 ≤ T) (hF : Input F A l L T) (hG : PowerReference G U w T)
    (hp : Path p v T) (n : ℕ) :
    Measurable (fun z : Ioc (0:ℝ) T × Configuration N =>
      regularized_loss F G U p n z.1 z.2) := by
  let P := fun s : Ioc (0:ℝ) T => particleMollify n (F s)
  have hi (s : Ioc (0:ℝ) T) := particleMollify_smooth
    (hF.law.integrable s.2.1.le).locallyIntegrable n
  have hm : Measurable (Function.uncurry P) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun V => continuousOn_iff_continuous_restrict.mp
        ((hF.law.continuous_particleMollify_time n V hT).mono Ioc_subset_Icc_self))
      (fun s => (hi s).continuous.measurable)
  have hl := gradient_measurable (f := fun s V => log (P s V)) hm.log
    (fun s => ((hi s).differentiable (by simp)).log fun V =>
      ((hF.envelope s (Ioc_subset_Icc_self s.2)).mollify_bounds hF.lower hF.upper n V).1.ne')
  obtain ⟨hg,hu⟩ := reference_joint hG
  have hq : Measurable fun z : Ioc (0:ℝ) T × Configuration N => p z.1 :=
    (continuousOn_iff_continuous_restrict.mp
      (hp.continuousOn.mono Ioc_subset_Icc_self)).measurable.comp measurable_fst
  exact (measurable_collisionForm.comp (measurable_snd.prodMk (hq.smul (hl.sub hu)))).mul
    (hg.mul ((hm.div hg).pow hq))

theorem cost_time_measurable (hT : 0 ≤ T) (hF : Input F A l L T)
    (hG : PowerReference G U w T) (hp : Path p v T) (K : Set (Configuration N)) :
    AEStronglyMeasurable (fun s => ∫ V in K, collisionForm V (p s • (A s V - U s V)) *
      powerDensity (F s) (G s) (p s) V) (volume.restrict (Ioc 0 T)) := by
  let H := fun s V => liminf (fun n => regularized_loss F G U p n s V) atTop
  have hm : Measurable (fun z : Ioc (0:ℝ) T × Configuration N => H z.1 z.2) :=
    Measurable.liminf (regularized_joint hT hF hG hp)
  have hi : AEMeasurable (fun s => ∫ V in K, H s V) (volume.restrict (Ioc 0 T)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
      (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict K)).measurable
  obtain ⟨_,_,ha⟩ := hF.score
  refine hi.aestronglyMeasurable.congr ?_
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioc] with s hs ht
  have h := Ioc_subset_Icc_self ht
  have h₁ := hF.envelope _ h
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h₁.pos,particleMollify_ae_tendsto h₁.integrable.locallyIntegrable,
    ae_all_iff.mpr (hs.1.particleGradient_log_mollify_tendsto h₁.integrable)] with V hv hf hd
  apply Tendsto.liminf_eq
  have hg := div_pos hv (hG.pos _ h V)
  exact ((collisionForm_continuous_right V).tendsto _ |>.comp
    (tendsto_const_nhds.smul ((tendsto_pi_nhds.mpr
      (fun i => hd i hv.ne')).sub tendsto_const_nhds))).mul
    (tendsto_const_nhds.mul ((hf.div_const (G s V)).rpow_const (Or.inl hg.ne')))

end FengWangKac.Sharp.PowerLocal
