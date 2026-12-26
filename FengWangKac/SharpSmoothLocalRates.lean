import FengWangKac.SharpSmoothLocalRate
import FengWangKac.SharpLocal

/-!
# The local rate reduction on a fixed finite time interval

The only remaining input beyond the global power bound is the uniform
first-marginal estimate for the smoothed equation.
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp

variable {l L p M T η D : ℝ}

structure LocalRates {n : ℕ} (K T : ℝ) (F : ℝ → Configuration n → ℝ)
    (u : ℝ → Velocity → ℝ) : Prop where
  pointwise : ∀ t ∈ Icc 0 T, LocalRate K (F t) (u t)
  entropy : ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
    sSup ((fun t => totalEntropy (marginalDensity hkn (F t)) (tensorDensity (u t))) '' Icc 0 T)
      ≤ K * ((k:ℝ)/n)^2
  distance : ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
    sSup ((fun t => ∫ x, |marginalDensity hkn (F t) x - tensorDensity (u t) x|) '' Icc 0 T)
      ≤ √(2*K) * ((k:ℝ)/n)

theorem local_rates_of_smoothed (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hT : 0 ≤ T)
    (hp : 1 < p) (hp' : p ≤ 2) (hM : 0 < M) (hη : 0 < η) (hD : 0 ≤ D) (n₀ : ℕ) :
    ∃ K > (0:ℝ), ∀ u, Reference l L G H u → AllPowers u T p M →
      SmoothFirstBound u T η D n₀ →
      ∀ {n : ℕ}, 1 ≤ n → ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity (u 0) → LocalRates K T F u := by
  obtain ⟨K,hK,hk⟩ := first_of_smoothed hl hL G H hp hp' hM hη hD n₀
  obtain ⟨C,hC,hpair⟩ := pair_bound hp
  have hd := sub_pos.mpr hp
  refine ⟨K + localConstant p C M,by unfold localConstant; positivity,?_⟩
  intro u hu ha hs n hn F hF h₀
  obtain ⟨_,_,_,hx⟩ := (ha hn F hF).1 h₀
  have ht' (t : ℝ) (ht : t ∈ Icc 0 T) : LocalRate (K + localConstant p C M) (F t) (u t) := by
    have hw := transfer_law hl hL hn (hu.profile 0 le_rfl) (hu.diff 0 le_rfl).continuous
      (hu.profile t ht.1) (hu.diff t ht.1).continuous hF h₀ ht.1
    have hf := (hu.profile t ht.1).toPositiveDensity
    exact local_rate hn hp hC.le hM.le hK.le hf hw (hx.moments t ht).1 (hx.moments t ht).2
      (hpair _ hf) (hk u T hu ha hs hn F hF h₀ t ht)
  refine ⟨ht',?_,?_⟩
  · intro k hk hkn
    refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (ht' t ht).entropy hk hkn
  · intro k hk hkn
    refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (ht' t ht).distance hk hkn

end FengWangKac.Sharp
