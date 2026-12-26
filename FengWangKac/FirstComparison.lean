import FengWangKac.FirstRelaxation
import FengWangKac.BoundedEntropyDrop
import FengWangKac.BoundedEntropyCoreBranch
import FengWangKac.RenyiEquilibrium

/-!
# The two comparisons in Section 6 with the stated parameter dependence

Both Rényi increments may be taken equal. The power in the short
comparison is one half. The large-time comparison uses the direct
dissipation estimate with no Hessian constant in its rate.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {L J : ℝ}

private theorem comparison_inputs {n : ℕ} (hn : 0 < n)
    {u : ℝ → Velocity → ℝ} {F : ℝ → Configuration n → ℝ} {a : InitialBounds}
    (hi : InitialDensity a (u 0)) (hF : IsWeakKacSolution F)
    (h₀ : F 0 = tensorDensity (u 0)) (hw : UniqueWeakKacFrom F)
    {l B : ℝ} (hl : 0 < l) (hB : 0 < B) (hM : GaussianProfile l B maxwellian)
    (hp : ∀ t, 0 ≤ t → GaussianProfile l B (u t)) :
    (∀ s t, 0 ≤ s → s ≤ t → MaxwellianEntropyContraction (F s) (F t)) ∧
    ∀ t, 0 ≤ t → EntropyPair (F t) (tensorDensity maxwellian) ∧
      EntropyPair (F t) (tensorDensity (u t)) := by
  have hd := (hw.entropy_contraction hn hF hi h₀).decay (hw.integrable_mul_log hi h₀ hF)
  have he := hF.integrable_energy_of_gaussian h₀ hi.pos hi.mass (ae_of_all _ hi.gaussian)
    (le_refl 0)
  have hc := hd.contracts hF he
  refine ⟨hc,?_⟩
  intro t ht
  have hinit : EntropyPair (F 0) (tensorDensity maxwellian) := by
    rw [h₀]
    exact gaussian_entropy_pair n hn hl hB (hp 0 le_rfl) hM
  have h : EntropyPair (F t) (tensorDensity maxwellian) :=
    ⟨hF.nonneg t ht,hinit.pos,hF.mass t ht,hinit.reference_mass,
      (hc 0 t le_rfl ht hinit.integrable).1⟩
  exact ⟨h,(entropy_change_of_reference hn (renyiIncrement_pos hl hB) hM.toPositiveDensity
    (hp t ht).toPositiveDensity (renyiIntegrable hl hB hM (hp t ht)) h).1⟩

/-- Lemma 6.1. Both Rényi integrands are integrable for the same increment. -/
theorem renyi_comparison_first (H I : ℝ) (hL : 0 < L) (hJ : 0 < J) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J →
      ∀ {n : ℕ}, 0 < n → ∀ u σ F, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ → ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau u → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (u 0) → UniqueWeakKacFrom F →
      (∀ t, 0 ≤ t → Integrable (renyiIntegrand r (u t) maxwellian) ∧
        Integrable (renyiIntegrand r maxwellian (u t)) ∧
        renyiDivergence r (u t) maxwellian + renyiDivergence r maxwellian (u t) ≤
          C * (velocityL1 (u t) maxwellian) ^ (1 / 2 : ℝ)) ∧
      ∀ s t, 0 ≤ s → s ≤ t →
        normalizedEntropy (F t) (tensorDensity (u t)) ≤
          (1 + 1 / r) * (1 + 1 / r) * normalizedEntropy (F s) (tensorDensity (u s)) +
          (1 + 1 / r) * renyiDivergence r (u s) maxwellian +
          renyiDivergence r maxwellian (u t) := by
  obtain ⟨l,hl,B,hB,hp⟩ := LocalLandauInputs.uniform_profile_first H I hL hJ
  obtain ⟨d,hd,D,hD,hM,hu⟩ := common_maxwellian_bounds hl hB
  have hr := renyiIncrement_pos hd hD
  refine ⟨_,hr,_,renyiPowerConstant_pos hd hD,?_⟩
  intro a hH hI h₀ h₁ n hn u σ F hi h hs hb hF h0 hw
  have hf := (h.upper_trace hi hs hb).local_inputs
  have hp' := fun t ht => hu _ (hp hH hI h₀ h₁ u hf t ht)
  obtain ⟨hc,he⟩ := comparison_inputs hn hi hF h0 hw hd hD hM hp'
  refine ⟨fun t ht => ⟨renyiIntegrable hd hD (hp' t ht) hM,
    renyiIntegrable hd hD hM (hp' t ht),renyi_power_bound hd hD (hp' t ht) hM⟩,?_⟩
  intro s t hs hst
  have ht := hs.trans hst
  exact renyi_entropy_comparison hn hr hr (hp' s hs).toPositiveDensity (hp' t ht).toPositiveDensity
    hM.toPositiveDensity (renyiIntegrable hd hD (hp' s hs) hM)
    (renyiIntegrable hd hD hM (hp' t ht)) (he s hs).2 (he t ht).1
    (hc s t hs hst (he s hs).1.integrable).2

/-- Lemma 6.2 for every positive particle count and every pair of times. -/
theorem entropy_comparison_first (H I : ℝ) (hL : 0 < L) (hJ : 0 < J) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J →
      ∀ {n : ℕ}, 0 < n → ∀ u σ F, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ → ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau u → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (u 0) → UniqueWeakKacFrom F →
      ∀ s t, 0 ≤ s → s ≤ t →
        normalizedEntropy (F t) (tensorDensity (u t)) ≤
          C * normalizedEntropy (F s) (tensorDensity (u s)) + C * exp (-c * s ^ (2 / 5 : ℝ)) := by
  obtain ⟨l,hl,B,hB,hp⟩ := LocalLandauInputs.uniform_profile_first H I hL hJ
  obtain ⟨d,hd,D,hD,hM,hu⟩ := common_maxwellian_bounds hl hB
  obtain ⟨A,hA,r,hr,hR⟩ := LocalLandauInputs.relaxation_first H I hL hJ
  obtain ⟨C,hC,c,hc,he⟩ := maxwellian_entropy_comparison hd hD hA.le hr
  refine ⟨C,hC,c,hc,?_⟩
  intro a hH hI h₀ h₁ n hn u σ F hi h hs hb hF h0 hw
  have hf := (h.upper_trace hi hs hb).local_inputs
  have hp' := fun t ht => hu _ (hp hH hI h₀ h₁ u hf t ht)
  obtain ⟨hcon,hpair⟩ := comparison_inputs hn hi hF h0 hw hd hD hM hp'
  exact he hn F u hp' (fun t ht => (hpair t ht).2) hcon (hR hH hI h₀ h₁ u hf)

end FengWangKac
