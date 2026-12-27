import FengWangKac.SharpSmoothedRate
import FengWangKac.SharpSmoothLocalRates

/-!
# The sharp local upper rate

The uniform constant is fixed before the choice of reference, particle
number, weak solution, marginal order and time. The interval includes zero.
Entropy is unnormalized and the distance is the integral of the absolute
difference without a factor of one half.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}

theorem local_rates_of_reference (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hT : 0 ≤ T) :
    ∃ K > (0:ℝ), ∀ u, Reference l L G H u →
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ∀ {n : ℕ}, 0 < n → ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity (u 0) → LocalRates K T F u := by
  obtain ⟨p,⟨hp,hp'⟩,M,hM,hpwr⟩ := all_powers hl hL hG hH hT
  obtain ⟨η,hη,D,hD,n₀,hs⟩ := smoothed_first_rate hl hL G H hT hp hp'.le hM
  obtain ⟨K,hK,hk⟩ := local_rates_of_smoothed hl hL G H hT hp hp'.le hM hη hD n₀
  refine ⟨K,hK,fun u hu hj hd => ?_⟩
  have ht (v : Velocity) : ContinuousOn (fun t => u t v) (Ici 0) :=
    hj.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
      fun t h => ⟨h,mem_univ _⟩
  have ha : AllPowers u T p M := fun {_} hn => hpwr u hu ht hd hn
  intro n hn
  exact hk u hu ha (hs u hu hj ha) hn

theorem sharp_local_rate (a : InitialBounds) (hT : 0 ≤ T) :
    ∃ K > (0:ℝ), ∀ f,
      InitialDensity a (f 0) → (∀ t, 0 ≤ t → ∀ v, 0 ≤ f t v) →
      ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, f t v) = 1) → LocallyBoundedFisher f →
      (∀ t, 0 < t → ∀ v,
        deriv (fun s => f s v) t = landauContraction (f t) (f t) v + 8 * π * f t v ^ 2) →
      ∀ {n : ℕ}, 0 < n → ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity (f 0) → LocalRates K T F f := by
  obtain ⟨l,hl,L,hL,G,hG,H,hH,hr⟩ := reference_of_original a
  obtain ⟨K,hK,hk⟩ := local_rates_of_reference hl hL hG.le hH.le hT
  refine ⟨K,hK,?_⟩
  intro f hi hp hj hs hm hI he n hn
  obtain ⟨σ,h⟩ := (IsLandauSolution.of_mass hp hj hs hm he).exists_frame
  have hb := h.local_norms_of_mass_fisher hi hs hm hI
  exact hk f (hr f σ hi h hs hb) hj hs hn

end FengWangKac.Sharp
