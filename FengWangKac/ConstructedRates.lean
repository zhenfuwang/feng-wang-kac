import FengWangKac.LandauLocalRates
import FengWangKac.KacBoundedUniqueness

/-!
# The two rates for a constructed particle family

The constants are common to all particle counts. The construction
requires only the initial density on the particle side. The same
bounds apply to every weak solution bounded on energy sublevels.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac
open LocalizedFlow

/-- The simultaneous conclusions of Theorems 1.3 and 1.5 and
Corollary 1.4, with the marginal estimates at every order. -/
structure ParticleRates {n : ℕ} (K D d : ℝ) (f : ℝ → Velocity → ℝ)
    (F : ℝ → Configuration n → ℝ) : Prop where
  finite : ∀ t : ℝ, 0 ≤ t →
    normalizedEntropy (F t) (tensorDensity (f t)) ≤ K / n * exp (K * t * √(log n)) ∧
    ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
      (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
        2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2)
  uniform : sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Ici 0) ≤
      D * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
    ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
      sSup ((fun t => ∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) '' Ici 0) ≤
        D * √(k : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ))

/-- Both rates for every solution bounded on energy sublevels. -/
theorem rates_of_bounded_particles (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau f → IsWeakKacSolution (N := n) F →
      F 0 = tensorDensity (f 0) → EnergyLocallyBounded F → ParticleRates K D d f F := by
  obtain ⟨b,hb⟩ := LandauUpperTrace.classical_inputs a
  obtain ⟨l,hl,U,hU,C,hC,c,hc,he⟩ := envelope_estimates a b
  obtain ⟨K,hK,hfin⟩ := BoundedEntropyEstimates.finite_rates a.gaussian_pos hl hU hC.le hc
  obtain ⟨D,hD,d,hd,hun⟩ := BoundedEntropyEstimates.uniform_rates_of_classical a b hl hU hC.le hc
  refine ⟨K,hK,D,hD,d,hd,?_⟩
  intro n hn f σ F hi h hs hnorm hF h₀ hbound
  have hf := hb f (h.upper_trace hi hs hnorm)
  let s : LocalizedFlow n := ⟨f,F,0⟩
  have he' := he hn s hf hF h₀ (hbound.envelope hn hF hi (Filter.EventuallyEq.of_eq h₀))
  exact ⟨hfin hn s he',hun hn s he' hf⟩

/-- Construction, uniqueness in the class bounded on energy sublevels,
and both rates for the very same solution. No particle hypothesis
appears on the input side, even for a single particle. -/
theorem constructed_particle_rates (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau f →
      ∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧ F 0 = tensorDensity (f 0) ∧
        EnergyLocallyBounded F ∧ (∀ G, IsWeakKacSolution G → EnergyLocallyBounded G →
          G 0 =ᵐ[volume] tensorDensity (f 0) → ∀ t, 0 ≤ t → F t =ᵐ[volume] G t) ∧
        ParticleRates K D d f F := by
  obtain ⟨K,hK,D,hD,d,hd,hr⟩ := rates_of_bounded_particles a
  refine ⟨K,hK,D,hD,d,hd,?_⟩
  intro n hn f σ hi h hs hb
  obtain ⟨F,hF,h₀,C,hC,c,hc,B,hB,b,hb',he⟩ := hi.exists_bounded_kac n
  have henv : KacEnvelope F := ⟨C,hC,c,hc,B,hB,b,hb',he⟩
  have hu := henv.energy_bounded
  refine ⟨F,hF,h₀,hu,?_,hr hn f σ F hi h hs hb hF h₀ hu⟩
  intro G hG hg hinit
  exact hu.unique hg hn hF hG ((Filter.EventuallyEq.of_eq h₀).trans hinit.symm)

end FengWangKac
