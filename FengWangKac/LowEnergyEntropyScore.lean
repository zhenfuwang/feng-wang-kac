import FengWangKac.KacFisherPropagationInformation

/-!
# Weak scores at every time for the low-energy branch

Propagation of Fisher information supplies the particle score at every
nonnegative time. We use that same representative in the entropy production
law. The localized score includes the logarithmic derivative of the energy
cutoff wherever it is positive.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {b : LandauBounds} {f : ℝ → Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ} {A : ℝ → Configuration N → Configuration N}

/-- The actual normalized low-energy trajectory. Its normalization is fixed
by the retained mass at time zero. -/
def lowEnergyLaw (L : ℝ) (F : ℝ → Configuration N → ℝ) (t : ℝ) :=
  localizedDensity (energyCutoff (smoothCutoff L)) (F t)
    (cutoffMass (smoothCutoff L) (F 0))

/-- The weak logarithmic gradient of the localized law relative to the
time-dependent tensor product. -/
def lowRelativeScore (L : ℝ) (f : ℝ → Velocity → ℝ)
    (A : ℝ → Configuration N → Configuration N) (t : ℝ) :=
  shiftScore (f t) (localizedScore (energyCutoff (smoothCutoff L)) (A t))

/-- Simultaneous choice of scores for the sharp Fisher bound and the weighted
entropy inequality. No regularity in time of the representatives is needed. -/
theorem UniqueWeakKacFrom.entropy_score (hw : UniqueWeakKacFrom F)
    (hn : 0 < N) (hF : IsWeakKacSolution F)
    (hf : InitialDensity a (f 0)) (hi : F 0 = tensorDensity (f 0)) :
    ∃ A, ParticleEntropyInputs f F A ∧
      ∀ t, 0 ≤ t → HasWeakScore (F t) (A t) ∧ normalizedParticleFisher (F t) (A t) ≤ a.I₀ := by
  have hI : 0 ≤ a.I₀ := by
    rw [← hf.fisher]
    exact integral_nonneg fun V => mul_nonneg (sq_nonneg _) (hf.nonneg V)
  have hp t ht := (hw.particleFisherBound hn hf (Filter.EventuallyEq.of_eq hi) t ht).information_le
    hI (hF.integrable ht) (hF.nonneg t ht) hn
  choose! A ha using fun t (ht : 0 ≤ t) => (hp t ht).1
  obtain ⟨C,hC,c,hc,D,hD,d,hd,he⟩ := hw.gaussian hf hi
  have hj (t) (ht : 0 ≤ t) : Integrable (fun V => F t V * log (F t V)) :=
    integrable_mul_log_of_energy_envelope hC hc hD hd (hF.integrable ht)
      (hF.integrable_energy_of_gaussian hi hf.pos hf.mass (ae_of_all _ hf.gaussian) ht) (he t ht)
  have hA : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasWeakScore (F t) (A t) ∧
      ∀ i, Integrable (fun V => ‖A t V i‖ ^ 2 * F t V) ∧
        (∫ V, ‖A t V i‖ ^ 2 * F t V) ≤ a.I₀ + 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := ha t (le_of_lt ht)
    have h' := ((hp t (le_of_lt ht)).2 _ h).1
    exact ⟨h,fun i => ⟨(h' i).1,(h' i).2.trans (le_add_of_nonneg_right zero_le_one)⟩⟩
  have hl := hF.local_entropy_law hC hc hD hd (by positivity : 0 < a.I₀ + 1) he hA
  obtain ⟨hfin,hp'⟩ := hl.compact hn hF hC hc hD hd he hj
  have hdiss := integrable_dissipation_of_compact_weights (fun s hs => hF.nonneg s hs.le)
    hn hj hfin hp'
  refine ⟨A,⟨hi,hF,hw,?_,.of_compact hF hn hj hdiss hp'⟩,?_⟩
  · exact (hA.and hdiss).mono fun _ h => ⟨h.1.1,h.2⟩
  · exact fun t ht => ⟨ha t ht,((hp t ht).2 _ (ha t ht)).2⟩

theorem ParticleEntropyInputs.low_score (h : ParticleEntropyInputs f F A)
    (hn : 0 < N) (hf : ClassicalInputs a b f)
    (ha : ∀ t, 0 ≤ t → HasWeakScore (F t) (A t)) :
    (∀ t, 0 ≤ t → HasWeakScore (lowEnergyLaw a.L₀ F t)
        (absoluteScore (f t) (lowRelativeScore a.L₀ f A t)) ∧
      HasWeakRelativeScore (lowEnergyLaw a.L₀ F t) (f t) (lowRelativeScore a.L₀ f A t)) ∧
    KacIntervalEntropyLaw (lowEnergyLaw a.L₀ F)
      (fun t => absoluteScore (f t) (lowRelativeScore a.L₀ f A t)) := by
  let ψ : ℝ → ℝ := fun x => smoothCutoff a.L₀ (x / N)
  have hψ : ContDiff ℝ ∞ ψ := (smoothCutoff_smooth a.L₀).comp (contDiff_id.div_const (N : ℝ))
  have hr (x : ℝ) (hx : 0 ≤ x) : ψ x ∈ Icc (0 : ℝ) 1 :=
    smoothCutoff_range a.L₀ _ (div_nonneg hx (Nat.cast_nonneg _))
  have hg := ae_of_all volume hf.initial.gaussian
  have hp := cutoffMass_pos_of_gaussian hn a.gaussian_pos hf.initial.nonneg hf.initial.mass hg
  obtain ⟨hlo,_,hs,_⟩ := h.weak.smooth_branches hn a.gaussian_pos h.initial
    hf.initial.pos hf.initial.mass hg
  unfold lowEnergyLaw
  simp only [lowRelativeScore,absolute_shiftScore,h.initial]
  refine ⟨?_,h.entropy.localized h.weak hψ hr hp⟩
  intro t ht
  have hh := (ha t ht).localized (h.weak.integrable ht) (energyCutoff_smooth a.L₀)
    (energyCutoff_compact hn a.L₀)
    (fun V => (hr (energy V) ((Nat.cast_nonneg _).trans (energy_ge_count V))).1)
    (cutoffMass (N := N) (smoothCutoff a.L₀) (tensorDensity (f 0)))
  have hc : Continuous (logGradient (f t)) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hf.initial.gradient_diff.continuous
    · exact (hf.flux t ht).diff.continuous
  exact ⟨hh,hh.relative (hlo.integrable ht) (hs t) hc⟩

end FengWangKac
