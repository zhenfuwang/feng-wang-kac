import FengWangKac.HigherCoupling
import FengWangKac.HigherLocalizedScore
import FengWangKac.HigherCutoff

/-!
# Uniform control of the normalized Hessian

The cutoff error in the order-two differential inequality contains
the full normalized Hessian. The dissipation in the order-one equation
absorbs it. A single constant works for every observation point.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac
open Higher

theorem hessian_ratio_of_gaussian {l L G I : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hG : 0 ≤ G) (hI : 0 ≤ I) :
    ∃ K > (0 : ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => hessianRatio (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ v, hessianRatio (u 0) v / bracket v ^ 4 ≤ I) →
      (∀ t, 0 ≤ t → GaussianProfile l L (u t)) →
      (∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      ∀ t, 0 ≤ t → ∀ v, hessianRatio (u t) v / bracket v ^ 4 ≤ K := by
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
  intro u σ h hu hscore hratio hi hg hgrad T hT v
  obtain ⟨χ,hχ,hk,hχb,hv,hχe⟩ := hcut v
  have hp (t) (ht : 0 < t) := (hg t ht.le).pos
  have hlow (t) (ht : 0 < t) := hs u σ h hu hp t ht (hg t ht.le) (hgrad t ht.le)
  refine coupled_hessian (D := E) h hu hp hscore hratio hgrad hC.le hb hI hi
    hχ hk hχb ?_ ?_ T hT v hv
  · intro t ht x hx
    have he : 0 ≤ hessianEnergy (σ t x) (u t) x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn := div_nonneg (mul_nonneg (weightedCutoff_pos 2 hx).le he) zero_le_two
    exact (hr u σ h hu t ht (hg t ht.le) (hgrad t ht.le) x χ A (D 2)
      hχ hx (hχb x).2 (hD 2).le (hχe 2) (hlow t ht x).1).trans
      (add_le_of_nonpos_left (neg_nonpos.mpr hn))
  · intro t ht x
    exact (hlow t ht x).2 (D 1) (hD 1).le (hw 1)

end FengWangKac
