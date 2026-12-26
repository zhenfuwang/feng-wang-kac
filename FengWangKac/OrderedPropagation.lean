import FengWangKac.OrderedCoupling
import FengWangKac.HigherCutoff

/-!
# Induction step in Proposition 2.6

The constants depend on the two differential inequalities, the common
Gaussian envelope, the logarithmic gradient bound and the previous
order. The localization is chosen after fixing the observation point.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.Ordered
open Higher Bernstein

variable {l L G I B P Q : ℝ} {m : ℕ}

theorem propagate (hm : 0 < m) (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G)
    (hI : 0 ≤ I) (hB : 0 ≤ B) (hP : 0 < P) (hQ : 0 < Q) :
    ∃ K > (0 : ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → GaussianProfile l L (u t)) →
      (∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      Trace m u → Trace (m+1) u →
      (∀ t, 0 ≤ t → ∀ v, scaled m u t v ≤ B) →
      (∀ v, scaled (m+1) u 0 v ≤ I) →
      Differential m P u σ → Differential (m+1) Q u σ →
      ∀ t, 0 ≤ t → ∀ v, scaled (m+1) u t v ≤ K := by
  obtain ⟨A,hA,c,hc,hq⟩ := landau_anisotropic_of_gaussian hL hl
  obtain ⟨D,hD,hw,hcut⟩ := exists_weightedCutoff hA hG
  let C := Q + 9 * D (m+1)
  let E := (P + 9 * D m) * (B + 1) + c / 2 * G ^ 2 * B
  let b := c / 4
  have hC : 0 < C := add_pos hQ (mul_pos (by norm_num) (hD _))
  have hb : 0 < b := by unfold b; positivity
  have hE : 0 < E := by have := hD m; unfold E; positivity
  let K := max I (C + (C+1)/b * E) + (C+1)/b * B
  have hK : 0 < K := add_pos_of_pos_of_nonneg
    (lt_of_lt_of_le (by positivity : 0 < C + (C+1)/b * E) (le_max_right _ _)) (by positivity)
  refine ⟨K,hK,?_⟩
  intro u σ h hu hg hgrad htr htr' hbound hi hlo hhi T hT v
  obtain ⟨χ,hχ,hk,hχb,hv,hχe⟩ := hcut v
  have hp (t) (ht : 0 < t) := (hg t ht.le).pos
  have ha (t) (ht : 0 < t) (x : Velocity) :=
    ((hq _ (fun w => (hp t ht w).le) (hg t ht.le).mass (hg t ht.le).upper).frame_bounds
      x (σ t x) (h.factor t ht x)).1
  refine coupled (D := E) h hu hp htr htr' hbound hC.le hb hI hi hχ hk hχb ?_ ?_ T hT v hv
  · intro t ht x hx
    have he : 0 ≤ energy (m+1) (σ t x) (u t) x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn := div_nonneg (mul_nonneg (weightedCutoff_pos (m+1) hx).le he) zero_le_two
    exact (hhi.localized (Nat.succ_pos _) h hu ht (hp t ht) (hgrad t ht.le x)
      hχ hx (hχb x).2 hQ.le (hD _).le (hχe (m+1)) (fun w => (ha t ht x w).2)).trans
      (add_le_of_nonpos_left (neg_nonpos.mpr hn))
  · intro t ht x
    have hd := hlo.localized hm h hu ht (hp t ht) (hgrad t ht.le x)
      (show ContDiff ℝ ∞ (1 : Velocity → ℝ) from contDiff_const)
      zero_lt_one le_rfl hP.le (hD _).le (hw m) (fun w => (ha t ht x w).2)
    have he := energy_lower m (smooth_space hu ht) (hp t ht) hc (fun p => (ha t ht x p).1)
    have hx : bernsteinX (u t) x ≤ G ^ 2 * bracket x ^ 2 := by
      simpa only [bernsteinX,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hgrad t ht.le x) 2
    exact hd.trans (absorption m (bracket_pos x) hc hP.le (hD m).le
      (ratio_nonneg _ _ _) (hbound t ht.le x) hx he)

end FengWangKac.Ordered
