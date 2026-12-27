import FengWangKac.HigherTraceCoupling
import FengWangKac.HigherPropagation

/-!
# Normalized Hessian propagation from an initial upper bound

The constants only depend on the Gaussian and score bounds and the
initial ratio bound. They are independent of the initial time interval
for each velocity ball, the observation point and the time horizon.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac
open Higher

variable {l L G I : ℝ}

/-- Uniform constants for every finite interval with the same input bounds. -/
theorem positive_hessian_ratio_on_intervals (hl : 0 < l) (hL : 0 < L)
    (hG : 0 ≤ G) (hI : 0 ≤ I) :
    ∃ K > (0 : ℝ), ∀ T u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → ∀ v, 0 < u t v) →
      HessianRatioTrace u I →
      (∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (u t)) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      ∀ t, 0 < t → t ≤ T → ∀ v, hessianRatio (u t) v / bracket v ^ 4 ≤ K := by
  obtain ⟨A,hA,c,hc,P,hP,hs⟩ := localized_score_of_gaussian hl hL hG
  obtain ⟨Q,hQ,hr⟩ := localized_hessian_of_gaussian hl hL hG
  obtain ⟨D,hD,hw,hcut⟩ := exists_weightedCutoff hA hG
  let C := Q + 9 * D 2
  let E := (P + 9 * D 1) * (G ^ 2 + 1) + c / 2 * G ^ 4
  let b := c / 4
  have hC : 0 < C := add_pos hQ (mul_pos (by norm_num) (hD 2))
  have hb : 0 < b := by unfold b; positivity
  have hE : 0 < E := by have := hD 1; unfold E; positivity
  let K := max I (C + (C+1)/b * E) + (C+1)/b * G^2
  have hK : 0 < K := add_pos_of_pos_of_nonneg
    (lt_of_lt_of_le (by positivity : 0 < C + (C+1)/b * E) (le_max_right _ _)) (by positivity)
  refine ⟨K,hK,?_⟩
  intro T u σ h hu hp htrace hg hgrad S hS hST v
  obtain ⟨χ,hχ,hk,hχb,hv,hχe⟩ := hcut v
  have hlow (t) (ht : 0 < t) (htS : t ≤ S) := hs u σ h hu hp t ht
    (hg t ht.le (htS.trans hST)) (hgrad t ht.le (htS.trans hST))
  refine coupled_hessian_of_trace (T := S) (D := E) h hu hp htrace
    (fun t ht hts => hgrad t ht.le (hts.trans hST)) hC.le hb hI hχ hk hχb ?_ ?_ hS v hv
  · intro t ht htS x hx
    have he : 0 ≤ hessianEnergy (σ t x) (u t) x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn := div_nonneg (mul_nonneg (weightedCutoff_pos 2 hx).le he) zero_le_two
    exact (hr u σ h hu t ht (hg t ht.le (htS.trans hST))
      (hgrad t ht.le (htS.trans hST)) x χ A (D 2)
      hχ hx (hχb x).2 (hD 2).le (hχe 2) (hlow t ht htS x).1).trans
      (add_le_of_nonpos_left (neg_nonpos.mpr hn))
  · intro t ht htS x
    exact (hlow t ht htS x).2 (D 1) (hD 1).le (hw 1)

theorem hessian_ratio_on_intervals (hl : 0 < l) (hL : 0 < L)
    (hG : 0 ≤ G) (hI : 0 ≤ I) :
    ∃ K > (0 : ℝ), ∀ T u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → ∀ v, 0 < u t v) →
      HessianRatioTrace u I →
      (∀ v, hessianRatio (u 0) v / bracket v ^ 4 ≤ I) →
      (∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (u t)) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      ∀ t, 0 ≤ t → t ≤ T → ∀ v, hessianRatio (u t) v / bracket v ^ 4 ≤ K := by
  obtain ⟨K,hK,hb⟩ := positive_hessian_ratio_on_intervals hl hL hG hI
  refine ⟨max I K,hK.trans_le (le_max_right _ _),?_⟩
  intro T u σ h hu hp htrace hi hg hgrad t ht htT v
  rcases ht.eq_or_lt with rfl | ht
  · exact (hi v).trans (le_max_left _ _)
  exact (hb T u σ h hu hp htrace hg hgrad t ht htT v).trans (le_max_right _ _)

theorem LocalBernstein.ratio_bound_of_trace {T : ℝ} {u : ℝ → Velocity → ℝ}
    {σ : ℝ → Velocity → DiffusionFrame} (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) (hI : 0 ≤ I)
    (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (htrace : HessianRatioTrace u I)
    (hi : ∀ v, hessianRatio (u 0) v / bracket v ^ 4 ≤ I)
    (hg : ∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (u t))
    (hgrad : ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) :
    ∃ K > (0 : ℝ), ∀ t, 0 ≤ t → t ≤ T → ∀ v, hessianRatio (u t) v / bracket v ^ 4 ≤ K := by
  obtain ⟨K,hK,hb⟩ := hessian_ratio_on_intervals hl hL hG hI
  exact ⟨K,hK,hb T u σ h hu hp htrace hi hg hgrad⟩

theorem hessian_ratio_of_gaussian_trace (hl : 0 < l) (hL : 0 < L)
    (hG : 0 ≤ G) (hI : 0 ≤ I) :
    ∃ K > (0 : ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      HessianRatioTrace u I →
      (∀ v, hessianRatio (u 0) v / bracket v ^ 4 ≤ I) →
      (∀ t, 0 ≤ t → GaussianProfile l L (u t)) →
      (∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      ∀ t, 0 ≤ t → ∀ v, hessianRatio (u t) v / bracket v ^ 4 ≤ K := by
  obtain ⟨K,hK,hb⟩ := hessian_ratio_on_intervals hl hL hG hI
  refine ⟨K,hK,?_⟩
  intro u σ h hu htrace hi hg hgrad t ht
  exact hb t u σ h hu (fun s hs => (hg s hs.le).pos) htrace hi
    (fun s hs _ => hg s hs) (fun s hs _ => hgrad s hs) t ht le_rfl

end FengWangKac
