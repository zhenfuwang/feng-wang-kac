import FengWangKac.SharpWeakEntropy
import FengWangKac.OriginalPaper

/-!
# The inverse particle number bound under the original assumptions

The statement uses the same scalar equation and the same class of solutions
as the original paper. It treats the full law and every marginal on a
closed time interval. The marginal estimates here use only exchangeability.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp

structure FiniteRate {n : ℕ} (B T : ℝ) (f : ℝ → Velocity → ℝ)
    (F : ℝ → Configuration n → ℝ) : Prop where
  pair : ∀ t ∈ Icc 0 T, EntropyPair (F t) (tensorDensity (f t))
  full : ∀ t ∈ Icc 0 T, normalizedEntropy (F t) (tensorDensity (f t)) ≤ B / n
  supremum : sSup ((fun t => normalizedEntropy (F t) (tensorDensity (f t))) '' Icc 0 T) ≤ B / n
  marginal : ∀ t ∈ Icc 0 T, ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
    let P := marginalDensity hkn (F t)
    let Q := tensorDensity (N := k) (f t)
    EntropyPair P Q ∧ totalEntropy P Q ≤ k * (B / n) ∧
      (∫ x, |P x - Q x|) ≤ √(2 * k * (B / n))

theorem inverse_particle_rate (a : InitialBounds) :
    ∃ A > (0 : ℝ), ∃ C > (0 : ℝ), ∀ f,
      InitialDensity a (f 0) → (∀ t, 0 ≤ t → ∀ v, 0 ≤ f t v) →
      ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, f t v) = 1) → LocallyBoundedFisher f →
      (∀ t, 0 < t → ∀ v,
        deriv (fun s => f s v) t = landauContraction (f t) (f t) v + 8 * π * f t v ^ 2) →
      ∀ {n : ℕ}, 0 < n → ∀ F : ℝ → Configuration n → ℝ,
        IsWeakKacSolution F → F 0 =ᵐ[volume] tensorDensity (f 0) →
        ∀ T, 0 ≤ T → FiniteRate (A * exp (C * T)) T f F := by
  obtain ⟨A,hA,C,hC,hr⟩ := weak_entropy_rate a
  refine ⟨A,hA,C,hC,?_⟩
  intro f hi hp hj hs hm hI he n hn F hF h₀ T hT
  obtain ⟨σ,h⟩ := (IsLandauSolution.of_mass hp hj hs hm he).exists_frame
  have hb := h.local_norms_of_mass_fisher hi hs hm hI
  have hpair := (weak_entropy_bounds hn hi h hs hb hF h₀).1
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) :
      normalizedEntropy (F t) (tensorDensity (f t)) ≤ A * exp (C * T) / n := by
    rw [mul_div_right_comm]
    exact (hr hn f σ F hi h hs hb hF h₀ t ht.1).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 hC.le)) (by positivity))
  refine ⟨fun t ht => hpair t ht.1,hbound,?_,?_⟩
  · refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact hbound t ht
  · intro t ht k hk hkn
    have hu : UniqueWeakKacFrom F := fun {_} hG he => hF.unique_product hn hi h₀ hG he
    have hx := hF.exchangeable_of_tensor_ae hu h₀ ht.1
    have hf := (h.upper_trace hi hs hb).local_inputs.positiveDensity t ht.1
    have hq := (hpair t ht.1).marginal hf hkn
    have hle := (hx.normalized_marginal (hpair t ht.1) hf hk hkn).trans (hbound t ht)
    refine ⟨hq,?_,(hq.pinsker hk).trans (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hle (by positivity)))⟩
    rw [totalEntropy_eq hk]
    exact mul_le_mul_of_nonneg_left hle (by positivity)

end FengWangKac.Sharp
