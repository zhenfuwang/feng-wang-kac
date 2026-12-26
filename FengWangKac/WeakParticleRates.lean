import FengWangKac.ConstructedRates
import FengWangKac.ParticleRatesCongr
import FengWangKac.KacWeakUniqueness

/-!
# Theorems 1.3 and 1.5 and Corollary 1.4 for every weak particle solution

The only particle inputs are the weak equation and the initial product
density up to almost-everywhere equality. In particular, the estimates
do not presuppose uniqueness or an entropy inequality.
-/

noncomputable section
open MeasureTheory Set Real
open scoped ContDiff

namespace FengWangKac

theorem ParticleRates.congr {n : ℕ} {K D d : ℝ} {f : ℝ → Velocity → ℝ}
    {F G : ℝ → Configuration n → ℝ} (hr : ParticleRates K D d f F)
    (he : ∀ t, 0 ≤ t → F t =ᵐ[volume] G t) : ParticleRates K D d f G := by
  constructor
  · intro t ht
    obtain ⟨hh,hm⟩ := hr.finite t ht
    refine ⟨(normalizedEntropy_congr_left (he t ht) _).symm.trans_le hh,?_⟩
    intro k hk hkn
    exact (marginal_distance_congr (he t ht) hkn _).symm.trans_le (hm hk hkn)
  · obtain ⟨hh,hm⟩ := hr.uniform
    constructor
    · rw [← Set.image_congr (s := Ici (0:ℝ)) (f := fun t =>
        normalizedEntropy (F t) (tensorDensity (f t))) (g := fun t =>
        normalizedEntropy (G t) (tensorDensity (f t))) (fun t ht =>
          normalizedEntropy_congr_left (he t ht) _)]
      exact hh
    · intro k hk hkn
      have hi : EqOn (fun t => ∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|)
          (fun t => ∫ x, |marginalDensity hkn (G t) x - tensorDensity (f t) x|) (Ici 0) :=
        fun t ht => marginal_distance_congr (he t ht) hkn _
      rw [← Set.image_congr hi]
      exact hm hk hkn

/-- The three convergence results, with constants chosen before the
particle count, the two evolutions, the marginal order and the time. -/
theorem weak_particle_rates (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau f → IsWeakKacSolution (N := n) F →
      F 0 =ᵐ[volume] tensorDensity (f 0) → ParticleRates K D d f F := by
  obtain ⟨K,hK,D,hD,d,hd,hs⟩ := constructed_particle_rates a
  refine ⟨K,hK,D,hD,d,hd,?_⟩
  intro n hn f σ F hi h hr hb hF h₀
  obtain ⟨G,hG,hinit,_,_,hg⟩ := hs hn f σ hi h hr hb
  exact hg.congr (hG.unique_product hn hi (Filter.EventuallyEq.of_eq hinit) hF
    ((Filter.EventuallyEq.of_eq hinit).trans h₀.symm))

end FengWangKac
