import FengWangKac.Markov

/-!
# Energy localization under a Markov evolution

If a positive propagator conserves the law of the energy for every input
density, it commutes with bounded cutoffs of the energy. We prove this by
transporting the first and second powers of the cutoff. Positivity gives a
nonnegative variance and conservation forces its integral to be zero.
This yields Maxwellian contraction for both branches of Section 3.1 using
only the evolution of the full density.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ}

namespace MarkovOperator

variable {P : MarkovOperator N} {F X : Configuration N → ℝ} {ξ : ℝ → ℝ}

/-- Conservation of energy in law for every nonnegative input. -/
def ConservesEnergy (P : MarkovOperator N) : Prop :=
  ∀ {F X}, P.Carries F X → (∀ᵐ V ∂volume, 0 ≤ F V) → PreservesEnergyLaw F X

private theorem variance_zero {x y z u : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x)
    (h : ∀ t : ℝ, 2 * t * y - t ^ 2 * x ≤ z)
    (he : z - 2 * (u * y) + u ^ 2 * x = 0) :
    y = u * x := by
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, mul_zero]
    exact le_antisymm (hyx.trans_eq hx.symm) hy
  have hc := h (y / x)
  field_simp at hc
  have hsq : (y - u * x) ^ 2 ≤ 0 := by
    linarith only [hc, congrArg (fun a => a * x) he]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private theorem cutoff_integrable {χ U : Configuration N → ℝ}
    (hm : Measurable χ) (hb : ∀ V, χ V ∈ Icc (0 : ℝ) 1) (hi : Integrable U) :
    Integrable (fun V => χ V * U V) := by
  refine hi.bdd_mul' hm.aestronglyMeasurable (c := 1) ?_
  filter_upwards with V
  rw [Real.norm_eq_abs, abs_of_nonneg (hb V).1]
  exact (hb V).2

/-- Conservation and positivity imply commutation with the energy cutoff. -/
theorem Carries.cutoff (h : P.Carries F X) (hP : P.ConservesEnergy)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (hξ : Measurable ξ)
    (hb : ∀ s, 0 ≤ s → ξ s ∈ Icc (0 : ℝ) 1) :
    P.Carries (fun V => energyCutoff ξ V * F V) (fun V => energyCutoff ξ V * X V) := by
  let χ := energyCutoff (N := N) ξ
  have hm : Measurable χ := hξ.comp (continuous_energy.measurable.div_const _)
  have hχ (V : Configuration N) : χ V ∈ Icc (0 : ℝ) 1 :=
    hb _ (div_nonneg ((Nat.cast_nonneg N).trans (energy_ge_count V)) (Nat.cast_nonneg _))
  let F₁ := fun V => χ V * F V
  let F₂ := fun V => χ V * F₁ V
  have i₁ : Integrable F₁ := cutoff_integrable hm hχ h.input_integrable
  have i₂ : Integrable F₂ := cutoff_integrable hm hχ i₁
  have hp : ∀ᵐ V ∂volume, 0 ≤ F₁ V :=
    hF.mono fun V hv => mul_nonneg (hχ V).1 hv
  obtain ⟨Y, hY⟩ := P.exists_output i₁
  obtain ⟨Z, hZ⟩ := P.exists_output i₂
  have hYX : Y ≤ᵐ[volume] X :=
    hY.mono h (hF.mono fun V hv => mul_le_of_le_one_left hv (hχ V).2)
  have hvar : ∀ᵐ V ∂volume, ∀ t : ℝ, 2 * t * Y V - t ^ 2 * X V ≤ Z V := by
    refine hY.support h hZ (a := fun t => 2 * t) (b := fun t => t ^ 2)
      (continuous_const.mul continuous_id') (continuous_id'.pow 2) ?_
    intro t
    filter_upwards [hF] with V hv
    unfold F₂ F₁
    linarith only [mul_nonneg (sq_nonneg (t - χ V)) hv]
  have hfirst := hP hY hp (fun s => ξ (s / N)) (hξ.comp (measurable_id.div_const _)) i₂
  have ieq : (fun V => χ V ^ 2 * F V) = F₂ := by
    funext V
    simp only [F₂, F₁, sq, mul_assoc]
  have iχ₂ : Integrable (fun V => χ V ^ 2 * F V) := ieq.symm ▸ i₂
  have hsecond := hP h hF (fun s => ξ (s / N) ^ 2)
    ((hξ.comp (measurable_id.div_const _)).pow_const 2) iχ₂
  change Integrable (fun V => χ V * Y V) ∧
    (∫ V, χ V * Y V) = (∫ V, F₂ V) at hfirst
  change Integrable (fun V => χ V ^ 2 * X V) ∧
    (∫ V, χ V ^ 2 * X V) = (∫ V, χ V ^ 2 * F V) at hsecond
  let W := fun V => Z V - 2 * (χ V * Y V) + χ V ^ 2 * X V
  have iw : Integrable W :=
    (hZ.output_integrable.sub (hfirst.1.const_mul 2)).add hsecond.1
  have hw : 0 ≤ᵐ[volume] W := by
    filter_upwards [hvar] with V hv
    change 0 ≤ Z V - 2 * (χ V * Y V) + χ V ^ 2 * X V
    linarith only [hv (χ V)]
  have hw₀ : (∫ V, W V) = 0 := by
    unfold W
    have iw₁ : Integrable (fun V => Z V - 2 * (χ V * Y V)) :=
      hZ.output_integrable.sub (hfirst.1.const_mul 2)
    rw [integral_add iw₁ hsecond.1,
      integral_sub hZ.output_integrable (hfirst.1.const_mul 2), integral_const_mul,
      hZ.mass, hfirst.2, hsecond.2, ieq]
    ring
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hw iw).mp hw₀
  have heq : Y =ᵐ[volume] fun V => χ V * X V := by
    filter_upwards [h.nonneg hF, hY.nonneg hp, hYX, hvar, hzero] with V hx hy hyx hv he
    exact variance_zero hx hy hyx hv he
  obtain ⟨g, hg, hg'⟩ := hY
  exact ⟨g, hg, hg'.trans heq⟩

/-- The normalizing factor can be any fixed scalar, including the retained
mass or the discarded mass. -/
theorem Carries.localized (h : P.Carries F X) (hP : P.ConservesEnergy)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F V) (hξ : Measurable ξ)
    (hb : ∀ s, 0 ≤ s → ξ s ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    P.Carries (localizedDensity (energyCutoff ξ) F p)
      (localizedDensity (energyCutoff ξ) X p) := by
  unfold localizedDensity
  simpa only [div_eq_inv_mul] using (h.cutoff hP hF hξ hb).smul p⁻¹

end MarkovOperator

namespace MarkovEvolution

variable {P : MarkovEvolution N} {F : ℝ → Configuration N → ℝ} {ξ : ℝ → ℝ}

/-- It suffices to know conservation for the operators starting at zero. -/
def ConservesEnergy (P : MarkovEvolution N) : Prop :=
  ∀ t, 0 ≤ t → (P.transition 0 t).ConservesEnergy

theorem Evolves.localized (h : P.Evolves F) (hP : P.ConservesEnergy)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F 0 V) (hξ : Measurable ξ)
    (hb : ∀ s, 0 ≤ s → ξ s ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    P.Evolves (fun t => localizedDensity (energyCutoff ξ) (F t) p) :=
  fun t ht => (h t ht).localized (hP t ht) hF hξ hb p

theorem Evolves.localized_contraction (h : P.Evolves F) (hP : P.ConservesEnergy)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F 0 V) (hξ : Measurable ξ)
    (hb : ∀ s, 0 ≤ s → ξ s ∈ Icc (0 : ℝ) 1) {p : ℝ} (hp : 0 ≤ p)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    MaxwellianEntropyContraction (localizedDensity (energyCutoff ξ) (F s) p)
      (localizedDensity (energyCutoff ξ) (F t) p) := by
  refine (h.localized hP hF hξ hb p).maxwellian_contraction ?_ s t hs hst
  filter_upwards [hF] with V hv
  have hx := hb _ (div_nonneg ((Nat.cast_nonneg N).trans (energy_ge_count V))
    (Nat.cast_nonneg N))
  exact div_nonneg (mul_nonneg hx.1 hv) hp

/-- The high-energy hypothesis in `high_bound` follows from transport of the
full density, conservation of the energy law and Maxwellian stationarity. -/
theorem Evolves.high_contraction (h : P.Evolves F) (hP : P.ConservesEnergy)
    (hF : ∀ᵐ V ∂volume, 0 ≤ F 0 V) (hξ : Measurable ξ)
    (hb : ∀ s, 0 ≤ s → ξ s ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : 0 ≤ q)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    MaxwellianEntropyContraction (localizedDensity (1 - energyCutoff ξ) (F s) q)
      (localizedDensity (1 - energyCutoff ξ) (F t) q) :=
  h.localized_contraction (ξ := fun a => 1 - ξ a) hP hF (measurable_const.sub hξ)
    (fun a ha => ⟨sub_nonneg.mpr (hb a ha).2, sub_le_self _ (hb a ha).1⟩) hq s t hs hst

end MarkovEvolution
end FengWangKac
