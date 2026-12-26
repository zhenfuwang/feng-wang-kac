import FengWangKac.BoundedEntropyCoreBranch
import FengWangKac.BoundedLogTest

/-!
# Time integration on the low-energy branch

Absolute entropy is monotone by compact contraction. The integral of the
logarithmic reference is continuous by the moving test identity. Together
they yield time integrability before any bound on entropy production.
Finally the time-independent normalization correction cancels from the
endpoint inequality and gives the integrated low-energy estimate.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ}

theorem LogTensorTestLaw.continuous_reference {G : ℝ → Configuration N → ℝ}
    {f : ℝ → Velocity → ℝ} (h : LogTensorTestLaw G f) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t => referenceIntegral (f t) (G t)) (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (h.time_integrable T hT) left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  exact (continuousOn_const.add hc).congr fun t ht => h.equation t ht.1

namespace LocalizedFlow

variable {s : LocalizedFlow N} {L l U C c : ℝ} {a : InitialBounds} {b : LandauBounds}

/-- The upper envelope passes to the normalized low branch. The bound
here can depend on N and on the retained mass. -/
theorem low_bounded (h : s.Core L l U) (hN : 0 < N) (hL : 0 < L)
    (hw : KacEnvelope s.F) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, s.low L t V ≤ M := by
  obtain ⟨B,hB,r,hr,_,_,_,_,he⟩ := hw
  have hp := h.retained_pos hN hL
  refine ⟨B / s.retained L, ?_⟩
  intro t ht
  filter_upwards [he t ht, h.kac.nonneg t ht] with V hV hn
  have hE := ParticleEntropyLimit.energy_nonneg V
  refine div_le_div_of_nonneg_right ?_ hp.le
  have hχ : energyCutoff (smoothCutoff L) V ≤ 1 :=
    (smoothCutoff_range L _ (div_nonneg hE (Nat.cast_nonneg _))).2
  exact (mul_le_of_le_one_left hn hχ).trans (hV.2.trans
    (mul_le_of_le_one_right hB.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hE))))

/-- The absolute entropy of the low branch is a weighted entropy plus a
fixed offset. The logarithmic test subtracts the evolving reference. -/
structure LowEntropyIdentity (s : LocalizedFlow N) (L : ℝ) : Prop where
  positive : 0 < s.retained L
  test : LogTensorTestLaw (s.low L) s.f
  monotone : AntitoneOn (fun t => absoluteEntropy (s.low L t)) (Ici 0)
  split : ∀ t, 0 ≤ t → s.lowEntropy L t =
    absoluteEntropy (s.low L t) - referenceIntegral (s.f t) (s.low L t)
  offset : ∃ k : ℝ, ∀ t, 0 ≤ t → absoluteEntropy (s.low L t) =
    weightedEntropy (smoothLowWeight L N) (s.F t) / s.retained L + k

theorem lowEntropyIdentity_of_compact (hN : 0 < N) (hu : ClassicalInputs a b s.f)
    (hi : s.F 0 = s.reference 0) (hF : IsWeakKacSolution s.F)
    (hw : KacEnvelope s.F) (hc : CompactEntropyContraction s.F)
    (hl : 0 < l) (hU : 0 < U) (hp : ∀ t, 0 ≤ t → GaussianProfile l U (s.f t)) :
    s.LowEntropyIdentity a.L₀ := by
  have h := core_of_compact hN hu hi hF hw hc hp
  have hL := a.gaussian_pos
  have hret := h.retained_pos hN hL
  have hf := hw.integrable_entropy hF (hF.integrable_energy_of_gaussian hi hu.initial.pos
    hu.initial.mass (ae_of_all _ hu.initial.gaussian) le_rfl)
  obtain ⟨hlo, _, hs, _⟩ := h.branches hN hL
  refine ⟨hret, ?_, ?_, ?_, ?_⟩
  · exact weak_logarithmic_test_of_bounded hlo (fun t _ => hs t) hu.smooth
      hu.initial.continuous hu.time_continuous hl hU hp hu.flux hu.divergence
      (low_bounded h hN hL hw)
  · rw [s.low_eq_smoothLowWeight]
    exact (hc.localized hF hf (smoothLowWeight_smooth _ _) (smoothLowWeight_range _ _) hret).antitone
  · intro t ht
    exact entropy_decomposition (hp t ht).pos (hu.continuous t ht) (hlo.integrable ht)
      (hs t) (h.lowPair hN hL hl hU t ht).integrable
  · rw [s.low_eq_smoothLowWeight]
    exact hF.absoluteEntropy_localized hf (smoothLowWeight_smooth _ _) (smoothLowWeight_range _ _) hret

namespace LowEntropyIdentity

theorem intervalIntegrable (h : s.LowEntropyIdentity L) (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (s.lowEntropy L) volume 0 T := by
  have ha : IntervalIntegrable (fun t => absoluteEntropy (s.low L t)) volume 0 T := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact h.monotone.mono Icc_subset_Ici_self
  have hr := (h.test.continuous_reference hT).intervalIntegrable_of_Icc (μ := volume) hT
  refine (ha.sub hr).congr_ae ?_
  rw [uIoc_of_le hT]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (h.split t ht.1.le).symm

theorem rate_integrable (h : s.LowEntropyIdentity L) (C c R T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (s.lowRate L C c R) volume 0 T :=
  (((h.test.time_integrable T hT).neg.sub
    (((h.intervalIntegrable T hT).add intervalIntegrable_const).const_mul (C * R))).sub
    intervalIntegrable_const).const_mul _

/-- Cancel the normalization offset and use the exact logarithmic
increment to convert the weighted estimate into the relative one. -/
theorem low_inequality (h : s.LowEntropyIdentity L) {R T : ℝ} (hT : 0 ≤ T)
    (hdrop : (∫ t in (0 : ℝ)..T, s.lowRate L C c R t) ≤
      weightedEntropy (smoothLowWeight L N) (s.F 0) - weightedEntropy (smoothLowWeight L N) (s.F T)) :
    s.lowEntropy L T ≤ s.lowEntropy L 0 + ∫ t in (0 : ℝ)..T,
      C * R * (s.lowEntropy L t + 1 / N) + C * exp (-c * R ^ 2) := by
  let g (t : ℝ) := C * R * (s.lowEntropy L t + 1 / N) + C * exp (-c * R ^ 2)
  let z (t : ℝ) := ∫ V, logTestDensity (s.f t) (s.low L t) V
  have hg : IntervalIntegrable g volume 0 T :=
    (((h.intervalIntegrable T hT).add intervalIntegrable_const).const_mul _).add
      intervalIntegrable_const
  have hz : IntervalIntegrable z volume 0 T := h.test.time_integrable T hT
  have hzn : IntervalIntegrable (fun t => -z t) volume 0 T := hz.neg
  have he (t : ℝ) : s.lowRate L C c R t = s.retained L * (-z t - g t) := by
    unfold lowRate z g
    rw [sub_add_eq_sub_sub]
  simp_rw [he] at hdrop
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hzn hg,
    intervalIntegral.integral_neg] at hdrop
  have hw : weightedEntropy (smoothLowWeight L N) (s.F T) / s.retained L -
      weightedEntropy (smoothLowWeight L N) (s.F 0) / s.retained L ≤
      (∫ t in (0 : ℝ)..T, z t) + ∫ t in (0 : ℝ)..T, g t := by
    rw [← sub_div, div_le_iff₀ h.positive]
    linarith only [hdrop]
  obtain ⟨k,hk⟩ := h.offset
  rw [h.split T hT, h.split 0 le_rfl, hk T hT, hk 0 le_rfl, h.test.equation T hT]
  unfold z g at hw
  linarith only [hw]

end LowEntropyIdentity

/-- Time integrability of the integrand used in the compact energy estimate. -/
theorem lowRate_intervalIntegrable (hN : 0 < N) (hu : ClassicalInputs a b s.f)
    (hi : s.F 0 = s.reference 0) (hF : IsWeakKacSolution s.F)
    (hw : KacEnvelope s.F) (hc : CompactEntropyContraction s.F)
    (hl : 0 < l) (hU : 0 < U) (hp : ∀ t, 0 ≤ t → GaussianProfile l U (s.f t))
    (C c R T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (s.lowRate a.L₀ C c R) volume 0 T :=
  (lowEntropyIdentity_of_compact hN hu hi hF hw hc hl hU hp).rate_integrable C c R T hT

/-- The remaining input for the rate reduction is an integrated estimate
on a smooth compact energy weight on the original law. -/
theorem boundedEntropyEstimates_of_compact (hN : 0 < N) (hu : ClassicalInputs a b s.f)
    (hi : s.F 0 = s.reference 0) (hF : IsWeakKacSolution s.F)
    (hw : KacEnvelope s.F) (hc : CompactEntropyContraction s.F)
    (hl : 0 < l) (hU : 0 < U) (hp : ∀ t, 0 ≤ t → GaussianProfile l U (s.f t))
    (hlow : ∀ R : ℝ, 0 < R → ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, s.lowRate a.L₀ C c R t) ≤
        weightedEntropy (smoothLowWeight a.L₀ N) (s.F 0) -
        weightedEntropy (smoothLowWeight a.L₀ N) (s.F T)) :
    s.BoundedEntropyEstimates a.L₀ l U C c := by
  have h := lowEntropyIdentity_of_compact hN hu hi hF hw hc hl hU hp
  refine ⟨core_of_compact hN hu hi hF hw hc hp, ?_⟩
  intro R hR T hT
  exact ⟨h.intervalIntegrable T hT, h.low_inequality hT (hlow R hR T hT)⟩

end LocalizedFlow
end FengWangKac
