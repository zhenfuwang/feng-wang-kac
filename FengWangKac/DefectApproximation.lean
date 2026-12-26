import FengWangKac.LowEnergyDefect
import FengWangKac.FisherPairBasic
import FengWangKac.MovingLog
import FengWangKac.DissipationReferenceLimit
import FengWangKac.EntropyReferenceLimit

/-!
# Proposition 3.5 for references with a differentiable score

The absolute particle score is fixed throughout the approximation.
Its quadratic collision cost is integrable whenever the original
relative cost is integrable. Smooth estimates therefore pass to the
limit with the same constants for the whole initial class, including
the initial time. No continuity of the logarithmic Hessian is required.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac

variable {N : ℕ} {K G H B b : ℝ} {f : Velocity → ℝ}
  {F : Configuration N → ℝ} {P : Configuration N → Configuration N}

private theorem dissipation_neg_field (F : Configuration N → ℝ)
    (P : Configuration N → Configuration N) :
    dissipationDensity F (-P) = dissipationDensity F P := by
  funext V
  have he : collisionForm V (-(P V)) = collisionForm V (P V) := by
    simpa using ims_collisionForm_smul V (P V) (-1)
  simp only [dissipationDensity,Pi.neg_apply,he]

/-- On a fixed energy sublevel, the relative and absolute dissipation
have the same integrability domain even for a nonsmooth reference. -/
theorem HasWeakRelativeScore.dissipation_iff (hP : HasWeakRelativeScore F f P)
    (hi : Integrable F) (hn : 0 ≤ᵐ[volume] F) (hs : Function.support F ⊆ lowEnergy K N)
    (hb : FluxBounds f G H) :
    Integrable (dissipationDensity F (absoluteScore f P)) ↔
      Integrable (dissipationDensity F P) := by
  have hA := hP.absolute hi hs hb.diff.continuous
  constructor
  · intro h
    have he : shiftScore f (absoluteScore f P) = P := by
      funext V
      exact add_sub_cancel_right _ _
    rw [← he]
    exact hA.integrable_shiftScore_dissipation hn hi hs h hb
  intro hd
  have hm : AEStronglyMeasurable (dissipationDensity F (absoluteScore f P)) volume := by
    let A := absoluteScore f P
    have hw : AEMeasurable (fun V => F V • A V) volume :=
      aemeasurable_pi_lambda _ fun i => (hA.integrable i).aemeasurable
    have he : dissipationDensity F A = fun V => collisionForm V (F V • A V) / F V / N := by
      funext V
      rw [dissipationDensity,ims_collisionForm_smul]
      by_cases hz : F V = 0
      · simp [hz]
      field_simp
    change AEStronglyMeasurable (dissipationDensity F A) volume
    rw [he]
    exact (((measurable_collisionForm.comp_aemeasurable
      (aemeasurable_id.prodMk hw)).div hi.aemeasurable).div_const _).aestronglyMeasurable
  have he : shiftScore f (-P) = -absoluteScore f P := by
    funext V
    simp only [absoluteScore,shiftScore,Pi.neg_apply]
    abel
  have hmj := hb.shiftScore_majorant hn hs (-P)
  rw [he,dissipation_neg_field,dissipation_neg_field] at hmj
  exact ((hd.const_mul 2).add
    ((hi.const_mul (2 * frozenConstant N K G H)).div_const (N:ℝ))).mono' hm hmj

/-- The mean defect is measurable through the derivative of the flux,
which need not be continuous. -/
private theorem measurable_mean (hb : FluxBounds f G H) (hw : FluxWeight f B b) :
    Measurable (meanDefect f) := by
  have hd : Differentiable ℝ (meanFlux f) := hb.weightedFlux_diff hw
  have hm : Measurable (velocityDivergence (meanFlux f)) := by
    rw [show velocityDivergence (meanFlux f) = FisherPair.trace ∘ fderiv ℝ (meanFlux f)
      from funext fun v => FisherPair.divergence_trace (hd v)]
    exact FisherPair.trace.continuous.measurable.comp (measurable_fderiv ℝ _)
  exact hm.add (hd.continuous.inner (𝕜 := ℝ) hb.diff.continuous).measurable

theorem HasWeakRelativeScore.integrable_defect_of_flux (hP : HasWeakRelativeScore F f P)
    (hi : Integrable F) (hn : 0 ≤ᵐ[volume] F) (hs : Function.support F ⊆ lowEnergy K N)
    (hb : FluxBounds f G H) (hw : FluxWeight f B b) :
    Integrable (fun V => meanFieldDefect f V * F V) := by
  have hm (i : Fin N) : Integrable (fun V => meanDefect f (V i) * F V) := by
    have hc : Continuous (fun V : Configuration N => meanDefectScale G H B b * bracket (V i)^2) := by
      simp only [bracket_sq]
      fun_prop
    refine (integrable_mul_lowEnergy hi hs hc).mono'
      (((measurable_mean hb hw).comp (continuous_apply i).measurable).aestronglyMeasurable.mul
        hi.aestronglyMeasurable) ?_
    filter_upwards [hn] with V hv
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ F V from hv)]
    exact mul_le_mul_of_nonneg_right (hb.meanDefect_bound hw _) hv
  simp only [meanFieldDefect,sub_mul,div_mul_eq_mul_div,Finset.sum_mul]
  refine Integrable.sub (Integrable.div_const (integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j hj => ?_) _) ((integrable_finset_sum _ fun i _ => hm i).div_const _)
  have hij := (Finset.mem_Ioi.mp hj).ne
  simp only [pairDefect,add_mul]
  exact (hP.integrable_directed hi hn hs hb hij).add
    (hP.integrable_directed hi hn hs hb hij.symm)

namespace DefectApproximation

/-- The approximating bounds must be selected before the reference density. -/
def Profiles : Prop :=
  ∀ l L G H : ℝ, 0 < l → 0 < L →
    ∃ l' > (0:ℝ), ∃ L' > (0:ℝ), ∃ G' H' : ℝ, ∀ f, GaussianProfile l L f →
    Continuous f → Differentiable ℝ (logDensity f) → FluxBounds f G H →
    ∃ g : ℕ → Velocity → ℝ,
      (∀ n, GaussianProfile l' L' (g n) ∧ ContDiff ℝ (1+1) (g n) ∧ FluxBounds (g n) G' H') ∧
      ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (f v)) ∧
        Tendsto (fun n => logGradient (g n) v) atTop (𝓝 (logGradient f v)) ∧
        Tendsto (fun n => logHessian (g n) v) atTop (𝓝 (logHessian f v))

/-- Stability needed for the left side of the estimate. -/
def DefectLimitLaw : Prop :=
  ∀ {f : Velocity → ℝ} {g : ℕ → Velocity → ℝ} {G H G' H' K B b D d : ℝ}
    {N : ℕ} {F : Configuration N → ℝ} {A : Configuration N → Configuration N},
    HasWeakScore F A → Integrable F → 0 ≤ᵐ[volume] F →
    Function.support F ⊆ lowEnergy K N → FluxBounds f G H → FluxWeight f B b →
    (∀ n, FluxBounds (g n) G' H') → (∀ n, FluxWeight (g n) D d) →
    (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) →
    (∀ x, Tendsto (fun n => logGradient (g n) x) atTop (𝓝 (logGradient f x))) →
    (∀ x, Tendsto (fun n => logHessian (g n) x) atTop (𝓝 (logHessian f x))) →
    Tendsto (fun n => integratedDefect (g n) F) atTop (𝓝 (integratedDefect f F))

end DefectApproximation

open DefectApproximation

/-- Limit reduction for Proposition 3.5. The particle density may be an
arbitrary representative, with the support condition imposed almost everywhere. -/
theorem ims_of_smooth_approximation (ha : Profiles) (hd : DefectLimitLaw)
    (G H K l L : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f →
      Continuous f → Differentiable ℝ (logDensity f) → FluxBounds f G H →
      EntropyPair F (tensorDensity f) →
      (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy K N) → HasWeakRelativeScore F f P →
      Integrable (dissipationDensity F P) →
      Integrable (fun V => meanFieldDefect f V * F V) ∧
      ∀ R : ℝ, 0 < R →
      integratedDefect f F ≤ dissipation F P +
        C * R * (normalizedEntropy F (tensorDensity f) + 1 / N) + C * exp (-c * R ^ 2) := by
  obtain ⟨l',hl',L',hL',G',H',happrox⟩ := ha l L G H hl hL
  obtain ⟨C,c,hC,hc,hest⟩ := ims_relative_defect_estimate G' H' K l' L' hK hl' hL'
  refine ⟨C,c,hC,hc,?_⟩
  intro N hN f F P hf hc₀ hd₀ hb hF hs hp hi
  let E := (lowEnergy K N).indicator F
  have he : F =ᵐ[volume] E := by
    filter_upwards [hs] with V hv
    by_cases hz : F V = 0
    · simp [E,Set.indicator,hz]
    exact (Set.indicator_of_mem (hv hz) F).symm
  have hs' : Function.support E ⊆ lowEnergy K N := Set.support_indicator_subset
  have hE := hF.congr_left he
  have hp' := hp.congr he
  have he' := hE.integrable_left
  have hn := hE.nonneg
  have hw := hf.fluxWeight hl hL
  refine ⟨(hp'.integrable_defect_of_flux he' hn hs' hb hw).congr
    (defectDensity_congr_right he.symm f),?_⟩
  rw [integratedDefect_congr_right he,dissipation_congr_left he,normalizedEntropy_congr_left he]
  obtain ⟨g,hg,hlim⟩ := happrox f hf hc₀ hd₀ hb
  have hg₀ (n) := (hg n).1
  have hg₁ (n) := (hg n).2.2
  have hg₂ (n) := (hg₀ n).fluxWeight hl' hL'
  have ht₀ (v) := (hlim v).1
  have ht₁ (v) := (hlim v).2.1
  have hA := hp'.absolute he' hs' hb.diff.continuous
  have hiA := (hp'.dissipation_iff he' hn hs' hb).mpr
    (hi.congr (dissipationDensity_congr_left he P))
  obtain ⟨hen,hent⟩ := hE.reference_tendsto hs' hl hL hl' hL' hf hg₀ ht₀
  have hdis := hA.dissipation_tendsto hn he' hs' hiA hb hg₁ ht₁
  have hdef := hd hA he' hn hs' hb hw hg₁ hg₂ ht₀ ht₁ (fun v => (hlim v).2.2)
  have heq : shiftScore f (absoluteScore f P) = P := funext fun V => add_sub_cancel_right _ _
  rw [heq] at hdis
  intro R hR
  have hlimR := (hdis.add ((hent.add_const (1 / (N:ℝ))).const_mul (C*R))).add_const
    (C * exp (-c * R ^ 2))
  refine le_of_tendsto_of_tendsto hdef hlimR (Eventually.of_forall fun n => ?_)
  exact (hest hN (g n) E _ (hg₀ n) (hg n).2.1 (hg₁ n) (hen n)
    (ae_of_all _ fun _ hv => hs' hv)
    (hA.relative he' hs' (hg₁ n).diff.continuous)
    (hA.integrable_shiftScore_dissipation hn he' hs' hiA (hg₁ n))).2 R hR

/-- The all-time form of Proposition 3.5. One pair of constants works
for all trajectories, including their initial slices. -/
theorem defect_all_times_of_smooth_approximation (ha : Profiles) (hd : DefectLimitLaw)
    (a : InitialBounds) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ t, 0 ≤ t → ∀ {N : ℕ}, 0 < N → ∀ (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N),
      (∀ᵐ V ∂volume, 0 ≤ F V) → (∫ V, F V) = 1 →
      (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy (energyThreshold a.L₀) N) →
      Integrable (entropyDensity F (tensorDensity (u t))) →
      HasWeakRelativeScore F (u t) P → Integrable (dissipationDensity F P) →
      Integrable (fun V => meanFieldDefect (u t) V * F V) ∧
      ∀ R : ℝ, 0 < R → integratedDefect (u t) F ≤ dissipation F P +
        C * R * (normalizedEntropy F (tensorDensity (u t)) + 1 / N) + C * exp (-c * R ^ 2) := by
  obtain ⟨l,hl,L,hL,G,_,H,_,hg⟩ := LandauUpperTrace.uniform_estimates a
  obtain ⟨C,c,hC,hc,h⟩ := ims_of_smooth_approximation ha hd G H (energyThreshold a.L₀) l L
    (zero_lt_one.trans (energyThreshold_gt_one a.gaussian_pos)) hl hL
  refine ⟨C,hC,c,hc,?_⟩
  intro u σ hi hu hs hb t ht n hn F P hp hm hk he hP hd'
  obtain ⟨hf,hb'⟩ := hg u (hu.upper_trace hi hs hb) t ht
  have hF : EntropyPair F (tensorDensity (u t)) :=
    ⟨hp,ae_of_all _ (tensorDensity_pos hf.pos),hm,tensorDensity_mass_one hf.mass,he⟩
  have hx : Continuous (u t) ∧ Differentiable ℝ (logDensity (u t)) := by
    rcases ht.eq_or_lt with rfl | ht'
    · exact ⟨hi.continuous,hi.log_diff⟩
    · exact ⟨(hu.space t ht').continuous,((hu.space t ht').differentiable (by simp)).log
        fun v => (hf.pos v).ne'⟩
  exact h hn (u t) F P hf hx.1 hx.2 hb' hF hk hP hd'

end FengWangKac
