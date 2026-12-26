import FengWangKac.EntropyEvolution
import FengWangKac.HighEnergy
import FengWangKac.Cutoff
import FengWangKac.BranchEntropy

/-!
# Maxwellian contraction from the Kac H-theorem

The tensor Maxwellian has a logarithm affine in the conserved energy.
Consequently its contribution cancels in entropy increments, even for the
noncompact high-energy branch. A finite initial energy moment suffices to
justify this cancellation. The proof uses entropy decay for the trajectory
at hand and does not require a transition kernel or uniqueness.
-/

noncomputable section

open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {D D₀ : Configuration N → ℝ}

/-- Finite absolute entropy and its monotonicity on a single trajectory. -/
structure KacEntropyDecay (F : ℝ → Configuration N → ℝ) : Prop where
  integrable : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V))
  antitone : AntitoneOn (fun t => absoluteEntropy (F t)) (Ici 0)

/-- The H-theorem on every subinterval, retaining the dissipation term. -/
structure KacIntervalEntropyLaw (F : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) : Prop where
  time_integrable : ∀ r t, 0 ≤ r → r ≤ t →
    IntervalIntegrable (fun s => dissipation (F s) (A s)) volume r t
  inequality : ∀ r t, 0 ≤ r → r ≤ t → absoluteEntropy (F t) ≤
    absoluteEntropy (F r) - ∫ s in r..t, dissipation (F s) (A s)

variable {A : ℝ → Configuration N → Configuration N}

/-- Starting at zero recovers the entropy inequality used in the low-energy estimate. -/
theorem KacIntervalEntropyLaw.from_zero (h : KacIntervalEntropyLaw F A) :
    AbsoluteEntropyLaw F A :=
  ⟨fun t ht => h.time_integrable 0 t le_rfl ht, fun t ht => h.inequality 0 t le_rfl ht⟩

/-- Nonnegativity of the collision form turns the interval H-theorem into
monotonicity of absolute entropy. -/
theorem KacEntropyDecay.of_hTheorem (hF : IsWeakKacSolution F)
    (hi : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V)))
    (h : KacIntervalEntropyLaw F A) : KacEntropyDecay F := by
  refine ⟨hi,?_⟩
  intro r hr t _ hrt
  apply (h.inequality r t hr hrt).trans
  apply sub_le_self
  exact intervalIntegral.integral_nonneg hrt fun s hs =>
    dissipation_nonneg (hF.nonneg s (le_trans hr hs.1)) (A s)

/-- The same implication when the H-theorem is available after restarting
the time variable at any nonnegative time. -/
theorem KacEntropyDecay.of_restarts (hF : IsWeakKacSolution F)
    (hi : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V)))
    (h : ∀ r, 0 ≤ r → AbsoluteEntropyLaw (fun s => F (r + s)) (fun s => A (r + s))) :
    KacEntropyDecay F := by
  refine ⟨hi,?_⟩
  intro r hr t _ hrt
  have he := (h r hr).inequality (t-r) (sub_nonneg.mpr hrt)
  simp only [add_sub_cancel, add_zero] at he
  apply he.trans
  apply sub_le_self
  exact intervalIntegral.integral_nonneg (sub_nonneg.mpr hrt) fun s hs =>
    dissipation_nonneg (hF.nonneg (r+s) (add_nonneg hr hs.1)) (A (r+s))

/-- The offset accounts for the unit added to each squared velocity in
the definition of total energy. -/
theorem logTensor_maxwellian (V : Configuration N) :
    logTensor maxwellian V = N * (1 / 2 - log maxwellianScale) - energy V / 2 := by
  rw [logTensor, tensorDensity, log_prod _ _ (fun i _ => (maxwellian_pos (V i)).ne'),
    energy_eq]
  simp only [log_maxwellian, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  ring

/-- Integrability of the stationary reference and conservation of its
expectation under any evolution preserving the distribution of energy. -/
theorem PreservesEnergyLaw.maxwellian_reference (h : PreservesEnergyLaw D₀ D)
    (hi : Integrable D₀) (he : Integrable (fun V => energy V * D₀ V)) :
    Integrable (fun V => logTensor maxwellian V * D V) ∧
      referenceIntegral maxwellian D = referenceIntegral maxwellian D₀ := by
  let c := (N : ℝ) * (1 / 2 - log maxwellianScale)
  have hi' : Integrable (fun V => (c - energy V / 2) * D₀ V) := by
    simp only [sub_mul, div_mul_eq_mul_div]
    exact (hi.const_mul c).sub (he.div_const 2)
  obtain ⟨hiD,heD⟩ := h (fun x => c - x / 2)
    (measurable_const.sub (measurable_id.div_const _)) hi'
  simp only [referenceIntegral,logTensor_maxwellian]
  exact ⟨hiD,congrArg (fun x : ℝ => x / N) heD⟩

/-- Absolute entropy and a finite Maxwellian reference term justify
splitting the relative entropy integral, including on the zero set. -/
theorem maxwellian_entropy_split (ha : Integrable (fun V => D V * log (D V)))
    (hm : Integrable (fun V => logTensor maxwellian V * D V)) :
    Integrable (entropyDensity D (tensorDensity maxwellian)) ∧
    normalizedEntropy D (tensorDensity maxwellian) =
      absoluteEntropy D - referenceIntegral maxwellian D := by
  have he : entropyDensity D (tensorDensity maxwellian) =
      fun V => D V * log (D V) - logTensor maxwellian V * D V := by
    funext V
    by_cases h : D V = 0
    · simp [entropyDensity,h]
    · rw [entropyDensity, log_div h (tensorDensity_pos maxwellian_pos V).ne', logTensor]
      ring
  unfold normalizedEntropy absoluteEntropy referenceIntegral
  rw [he, integral_sub ha hm]
  exact ⟨ha.sub hm,by ring⟩

/-- The Maxwellian entropy is finite and differs from the absolute entropy
by a time-independent constant. -/
theorem KacEntropyDecay.maxwellian (h : KacEntropyDecay F) (hF : IsWeakKacSolution F)
    (he : Integrable (fun V => energy V * F 0 V)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (entropyDensity (F t) (tensorDensity FengWangKac.maxwellian)) ∧
      normalizedEntropy (F t) (tensorDensity FengWangKac.maxwellian) =
        absoluteEntropy (F t) - referenceIntegral FengWangKac.maxwellian (F 0) := by
  obtain ⟨hi,hc⟩ := (hF.preservesEnergyLaw ht).maxwellian_reference (hF.integrable le_rfl) he
  rw [← hc]
  exact maxwellian_entropy_split (h.integrable t ht) hi

/-- Contraction for any pair of times on the given trajectory. Initial
relative entropy integrability in the definition follows independently. -/
theorem KacEntropyDecay.contracts (h : KacEntropyDecay F) (hF : IsWeakKacSolution F)
    (he : Integrable (fun V => energy V * F 0 V))
    (r t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) : MaxwellianEntropyContraction (F r) (F t) := by
  intro _
  obtain ⟨hi,h₁⟩ := h.maxwellian hF he (hr.trans hrt)
  obtain ⟨_,h₂⟩ := h.maxwellian hF he hr
  refine ⟨hi,?_⟩
  rw [h₁,h₂]
  exact sub_le_sub (h.antitone hr (hr.trans hrt) hrt) le_rfl

/-- A Gaussian initial tensor yields a finite energy moment along the whole
weak trajectory. Positivity of the Gaussian constant follows from the bound. -/
theorem IsWeakKacSolution.integrable_energy_of_gaussian (hF : IsWeakKacSolution F)
    {f : Velocity → ℝ} {L t : ℝ} (hproduct : F 0 = tensorDensity f)
    (hpos : ∀ v, 0 < f v) (hmass : (∫ v, f v) = 1)
    (hgauss : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L)) (ht : 0 ≤ t) :
    Integrable (fun V => energy V * F t V) := by
  have hL : 0 < L := by
    obtain ⟨v,hv⟩ := hgauss.exists
    exact pos_of_mul_pos_left ((hpos v).trans_le hv) (exp_pos _).le
  have hθ : 0 < 2 * energyTilt L := by unfold energyTilt; positivity
  have hi := Integrable.of_integral_ne_zero (hmass.trans_ne one_ne_zero)
  have hlaw := hF.preservesEnergyLaw ht
  rw [hproduct] at hlaw
  obtain ⟨he,_⟩ := hlaw.exponential_moment
    (tiltedDensity_of_gaussian hL hi (ae_of_all _ fun v => (hpos v).le) hgauss).1
  refine (he.div_const (2 * energyTilt L)).mono'
    (continuous_energy.aestronglyMeasurable.mul (hF.integrable ht).aestronglyMeasurable) ?_
  filter_upwards [hF.nonneg t ht] with V hV
  have hE := (Nat.cast_nonneg N).trans (energy_ge_count V)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hE hV), le_div_iff₀' hθ, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hV
  linarith only [add_one_le_exp (2 * energyTilt L * energy V)]

/-- Multiplication by the complementary cutoff and division by its mass
preserve energy integrability at each time. -/
theorem integrable_energy_high (L q : ℝ) (he : Integrable (fun V => energy V * D V)) :
    Integrable (fun V => energy V * localizedDensity (1 - energyCutoff (smoothCutoff L)) D q V) := by
  let χ : Configuration N → ℝ := 1 - energyCutoff (smoothCutoff L)
  have hc : Continuous χ := continuous_const.sub (energyCutoff_smooth L).continuous
  have hb (V : Configuration N) : ‖χ V‖ ≤ 1 := by
    have hx : energyCutoff (smoothCutoff L) V ∈ Icc (0 : ℝ) 1 :=
      smoothCutoff_range _ _ (div_nonneg ((Nat.cast_nonneg N).trans (energy_ge_count V))
        (Nat.cast_nonneg _))
    change ‖1 - energyCutoff (smoothCutoff L) V‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self _ hx.1
  refine ((he.bdd_mul hc.aestronglyMeasurable ⟨1,hb⟩).div_const q).congr ?_
  filter_upwards with V
  change χ V * (energy V * D V) / q = energy V * (χ V * D V / q)
  ring

/-- Finiteness of absolute entropy passes to any branch localized by a
bounded nonnegative cutoff, including cutoffs with zeros. -/
theorem KacEntropyDecay.integrable_localized (h : KacEntropyDecay F)
    (hF : IsWeakKacSolution F) {χ : Configuration N → ℝ} {q : ℝ} (hq : 0 < q)
    (hχ : Measurable χ) (hbound : ∀ᵐ V ∂volume, χ V ∈ Icc 0 1)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun V => localizedDensity χ (F t) q V * log (localizedDensity χ (F t) q V)) := by
  have he (D : Configuration N → ℝ) : entropyDensity D (fun _ => 1) =
      fun V => D V * log (D V) := by funext V; simp [entropyDensity]
  have hi : Integrable (entropyDensity (F t) (fun _ => 1)) := by
    rw [he]
    exact h.integrable t ht
  rw [← he]
  exact integrable_entropyDensity_localized hq hχ hbound (hF.integrable ht)
    (ae_of_all _ fun _ => zero_lt_one) hi

/-- For the complementary branch the only additional entropy input is
its interval H-theorem. Finiteness already follows from the full law. -/
theorem KacEntropyDecay.high_of_hTheorem (h : KacEntropyDecay F)
    (hF : IsWeakKacSolution F) {L q : ℝ} (hq : 0 < q)
    (hw : IsWeakKacSolution (fun t => localizedDensity (1 - energyCutoff (smoothCutoff L)) (F t) q))
    (hl : KacIntervalEntropyLaw
      (fun t => localizedDensity (1 - energyCutoff (smoothCutoff L)) (F t) q) A) :
    KacEntropyDecay (fun t => localizedDensity (1 - energyCutoff (smoothCutoff L)) (F t) q) := by
  apply KacEntropyDecay.of_hTheorem hw _ hl
  apply h.integrable_localized hF hq
    (measurable_const.sub (energyCutoff_smooth L).continuous.measurable)
  filter_upwards with V
  have hx : energyCutoff (smoothCutoff L) V ∈ Icc (0 : ℝ) 1 :=
    smoothCutoff_range _ _ (div_nonneg ((Nat.cast_nonneg N).trans (energy_ge_count V))
      (Nat.cast_nonneg _))
  exact ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

end FengWangKac
