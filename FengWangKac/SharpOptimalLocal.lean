import FengWangKac.SharpLocalUpper
import FengWangKac.SharpLocalLower
import FengWangKac.OriginalPaperTopology

/-! # Matching local entropy and distance rates for anisotropic Gaussian data -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp

open Lower
variable {A : Velocity →L[ℝ] Velocity} {u : ℝ → Velocity → ℝ} {T : ℝ}

/-- The upper bounds apply for every positive particle count. Both lower
bounds hold at a single time beyond a common particle threshold. -/
def OptimalLocalRates (T : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∃ K > (0:ℝ), ∃ b > (0:ℝ), ∃ t ∈ Ioc 0 T, ∃ n₀ : ℕ, ∀ {n : ℕ}, 0 < n →
    (∃ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P ∧
      P 0 = tensorDensity (u 0) ∧ UniqueWeakKacFrom P) ∧
    ∀ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P →
      P 0 =ᵐ[volume] tensorDensity (u 0) →
      LocalRates K T P u ∧ (n₀ ≤ n → Matching b (P t) (u t))

theorem optimal_local_rates (hg : Anisotropic A (u 0))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v)
    (hj : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, u t v) = 1) (hI : LocallyBoundedFisher u)
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2)
    (hT : 0 < T) : OptimalLocalRates T u := by
  obtain ⟨a,hi⟩ := hg.initial
  obtain ⟨K,hK,hb⟩ := sharp_local_rate a hT.le
  obtain ⟨t,ht,b,hpos,hmch⟩ := sharp_local_lower hg hp hj hs hm hI he hT
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hmch
  refine ⟨K,hK,b,hpos,t,ht,n₀,?_⟩
  intro n hn
  obtain ⟨P,hP,h₀,hu,_⟩ := hi.exists_unique_weak_kac hn
  exact ⟨⟨P,hP,h₀,hu⟩,fun Q hQ hQ₀ => ⟨hb u hi hp hj hs hm hI he hn Q hQ hQ₀,
    fun h => hn₀ n h Q hQ hQ₀⟩⟩

theorem optimal_local_rates_of_continuity (hg : Anisotropic A (u 0))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v)
    (hc : ContinuousLandauC0 u) (hl : ContinuousLandauL1 u)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2)
    (hT : 0 < T) : OptimalLocalRates T u := by
  obtain ⟨a,hi⟩ := hg.initial
  have hb := local_norms_of_continuity hc hl
  obtain ⟨σ,h⟩ := (IsLandauSolution.of_local_norms hp hc.joint hs hb he).exists_frame
  obtain ⟨hm,hI⟩ := (h.local_norms_iff_mass_fisher hi hs).mp hb
  exact optimal_local_rates hg hp hc.joint hs (fun t ht => hm t ht.le)
    (.of_bound (I := a.I₀) (fun t ht => hI t ht.le)) he hT

end FengWangKac.Sharp
