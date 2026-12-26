import FengWangKac.FirstRelaxation
import FengWangKac.RenyiEquilibrium
import FengWangKac.LandauNondivergence
import FengWangKac.MassFisherRates

/-!
# One-particle estimates in Section 6

Choose a single Rényi increment in both directions. The same profiles
produce a power estimate for the sum and explicit decay of that sum.
All constants precede the initial Hessian parameter, the choice of a
classical trajectory and the observation time.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

namespace SectionSix

/-- Auxiliary constants for the L¹ and Rényi estimates after Pinsker. -/
def distanceConstant (A : ℝ) := √(2 * (2*A))

def divergenceConstant (A B : ℝ) := B * (distanceConstant A) ^ (1 / 2 : ℝ)

/-- Both directions in Lemma 6.1 and the explicit decay used in Lemma 6.2.
The Fisher and moment bounds used to justify the equation may be local. -/
structure EquilibriumBounds (A d r B : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  positive : ∀ t, 0 ≤ t → PositiveDensity (u t)
  identity : LandauEntropyIdentity u
  relaxation : EquilibriumRelaxation A d (fun t => velocityEntropy (u t) maxwellian)
  entropy : ∀ t, 0 ≤ t →
    velocityEntropy (u t) maxwellian ≤ 2*A * exp (-d * t ^ (2 / 5 : ℝ))
  distance : ∀ t, 0 ≤ t →
    velocityL1 (u t) maxwellian ≤ √(2 * velocityEntropy (u t) maxwellian) ∧
    √(2 * velocityEntropy (u t) maxwellian) ≤
      distanceConstant A * exp (-(d/2) * t ^ (2 / 5 : ℝ))
  integrable : ∀ t, 0 ≤ t → Integrable (renyiIntegrand r (u t) maxwellian) ∧
    Integrable (renyiIntegrand r maxwellian (u t))
  power : ∀ t, 0 ≤ t →
    renyiDivergence r (u t) maxwellian + renyiDivergence r maxwellian (u t) ≤
      B * (velocityL1 (u t) maxwellian) ^ (1 / 2 : ℝ)
  decay : ∀ t, 0 ≤ t →
    renyiDivergence r (u t) maxwellian + renyiDivergence r maxwellian (u t) ≤
      divergenceConstant A B * exp (-(d/4) * t ^ (2 / 5 : ℝ))

theorem equilibrium {L J : ℝ} (H I : ℝ) (hL : 0 < L) (hJ : 0 < J) :
    ∃ A > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∃ B > (0:ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J →
      ∀ u, InitialDensity a (u 0) → IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, u t v) = 1) → LocallyBoundedFisher u →
      EquilibriumBounds A d r B u := by
  obtain ⟨l,hl,U,hU,hprof⟩ := LocalLandauInputs.uniform_profile_first H I hL hJ
  obtain ⟨b,hb,D,hD,hM,hcommon⟩ := common_maxwellian_bounds hl hU
  obtain ⟨A,hA,d,hd,hr⟩ := LocalLandauInputs.relaxation_first H I hL hJ
  have hB := renyiPowerConstant_pos hb hD
  refine ⟨A,hA,d,hd,_,renyiIncrement_pos hb hD,_,hB,?_⟩
  intro a hH hI h₀ h₁ u hi hu hs hm hF
  obtain ⟨σ,h⟩ := hu.exists_frame
  have hf := (h.upper_trace hi hs (h.local_norms_of_mass_fisher hi hs hm hF)).local_inputs
  have hp (t : ℝ) (ht : 0 ≤ t) := hcommon _ (hprof hH hI h₀ h₁ u hf t ht)
  have hrel := hr hH hI h₀ h₁ u hf
  have hdist (t) (ht : 0 ≤ t) := velocity_pinsker hb hD (hp t ht) hM
  have hpow (t) (ht : 0 ≤ t) := renyi_power_bound hb hD (hp t ht) hM
  refine ⟨hf.positiveDensity,hf.entropy_identity,hrel,hrel.bound hA.le hd,?_,
    fun t ht => ⟨renyiIntegrable hb hD (hp t ht) hM,renyiIntegrable hb hD hM (hp t ht)⟩,
    hpow,?_⟩
  · intro t ht
    refine ⟨hdist t ht,(Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (hrel.bound hA.le hd t ht) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_⟩
    unfold distanceConstant
    rw [← mul_assoc,Real.sqrt_mul (by positivity),← Real.exp_half]
    ring_nf
  · intro t ht
    have he := renyiDecayOfRelaxation (by positivity) hB.le (by norm_num : (0:ℝ) ≤ 1 / 2)
      (velocityL1_nonneg _ _) (hrel.bound hA.le hd t ht) (hdist t ht) (hpow t ht)
    rw [show d * (1/2) / 2 = d/4 by ring] at he
    exact he

end SectionSix
end FengWangKac
