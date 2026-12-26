import FengWangKac.WeakEntropyBounds

/-!
# The estimates of Theorems 1.3 and 1.5 with every intermediate marginal bound

The finite-time bound includes both the sharper constant from the end of
Section 3 and the displayed inequality of Corollary 1.4. The uniform bound
holds for each time as well as for the supremum over nonnegative times.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

structure OriginalRates {n : ℕ} (K D d : ℝ) (f : ℝ → Velocity → ℝ)
    (F : ℝ → Configuration n → ℝ) : Prop extends ParticleRates K D d f F where
  entropy_pair : ∀ t, 0 ≤ t → EntropyPair (F t) (tensorDensity (f t))
  chain : ∀ t, 0 ≤ t → ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
    let H := normalizedEntropy (F t) (tensorDensity (f t))
    let Hk := normalizedEntropy (marginalDensity hkn (F t)) (tensorDensity (f t))
    Hk ≤ H ∧
    (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤ √(2 * k * Hk) ∧
    √(2 * k * Hk) ≤ √(2 * k * H) ∧ √(2 * k * H) ≤ √(4 * k * H) ∧
    √(4 * k * H) ≤ 2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2)
  pointwise : ∀ t, 0 ≤ t →
    normalizedEntropy (F t) (tensorDensity (f t)) ≤ D * exp (-d * (log n) ^ (1 / 5 : ℝ)) ∧
    ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
      (∫ x, |marginalDensity hkn (F t) x - tensorDensity (f t) x|) ≤
        D * √(k : ℝ) * exp (-d * (log n) ^ (1 / 5 : ℝ))

theorem original_rates (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau f → IsWeakKacSolution (N := n) F →
      F 0 =ᵐ[volume] tensorDensity (f 0) → OriginalRates K D d f F := by
  obtain ⟨K,hK,D,hD,d,hd,hr⟩ := weak_particle_rates a
  refine ⟨K,hK,D,hD,d,hd,?_⟩
  intro n hn f σ F hi h hs hb hF h₀
  obtain ⟨hp,he,hm⟩ := weak_entropy_bounds hn hi h hs hb hF h₀
  have hu : UniqueWeakKacFrom F := fun {_} hG he => hF.unique_product hn hi h₀ hG he
  have hr' := hr hn f σ F hi h hs hb hF h₀
  refine ⟨hr',hp,?_,?_⟩
  · intro t ht k hk hkn
    have he' := hF.exchangeable_of_tensor_ae hu h₀ ht
    have hf := (h.upper_trace hi hs hb).local_inputs.positiveDensity t ht
    have hj := he'.normalized_marginal (hp t ht) hf hk hkn
    refine ⟨hj,((hp t ht).marginal hf hkn).pinsker hk,
      sqrt_le_sqrt (mul_le_mul_of_nonneg_left hj (by positivity)),sqrt_le_sqrt ?_,
      finiteTimeMarginalBound hK.le (hr'.finite t ht).1 le_rfl⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg k)) (hp t ht).entropy_nonneg
  intro t ht
  refine ⟨le_trans (le_csSup he ⟨t,ht,rfl⟩) hr'.uniform.1,?_⟩
  intro k hk hkn
  exact le_trans (le_csSup (hm hk hkn) ⟨t,ht,rfl⟩) (hr'.uniform.2 hk hkn)

end FengWangKac
