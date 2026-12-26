import FengWangKac.OrderedTracePropagation
import FengWangKac.OrderedTraceContinuity
import FengWangKac.OrderedInduction

/-!
# The ordered induction with a single upper trace

The top scalar trace controls every lower trace by spatial interpolation.
Apply the continuous induction only at those lower orders. At the final
order start the localized maximum principle strictly after time zero.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.Ordered
open Higher Bernstein HigherBernstein

variable {l L G A : ℝ}

theorem log_induction_of_upper_trace (U : ℝ) (m : ℕ) (hm : 0 < m)
    (hl : 0 < l) (hL : 0 < L) (hG : 0 < G) (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → GaussianProfile l L (u t)) →
      (∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      UpperTrace m u U →
      Jets m (logDensity (u 0)) → LogBounds m A (u 0) →
      ∀ t, 0 ≤ t → LogBounds m C (u t) := by
  induction m,hm using Nat.le_induction with
  | base =>
    exact ⟨G,hG,fun _ _ _ _ _ hgrad _ _ _ t ht => log_one (hgrad t ht)⟩
  | succ m hm _ =>
    obtain ⟨B,hB,hb⟩ := log_induction m hm hl hL hG hA
    obtain ⟨P,hP,hp⟩ := density_bounds m hB.le
    obtain ⟨I,hI,hi⟩ := density_bounds (m+1) hA
    obtain ⟨Q,hQ,hq⟩ := positive_order_inequality_of_gaussian m hm hl hL hG.le hP
    obtain ⟨R,hR,hr⟩ := positive_order_inequality_of_gaussian (m+1) (by omega) hl hL hG.le hP
    obtain ⟨K,hK,hk⟩ := propagate_of_trace hm hl hL hG.le
      ((tensorBound_nonneg (m+1) I).trans (le_max_left _ U)) (tensorBound_nonneg m P) hQ hR
    refine ⟨B + √K + 2 ^ m * P * B,by positivity,?_⟩
    intro u σ h hu hg hgrad htr hj hin t ht
    have hpos (s) (hs : 0 ≤ s) := (hg s hs).pos
    have jets (s) (hs : 0 ≤ s) : Jets (m+1) (logDensity (u s)) := by
      rcases hs.eq_or_lt with rfl|hs
      · exact hj
      · exact jets_of_smooth _ ((smooth_space hu hs).log fun v => (hpos s hs.le v).ne')
    have hd₀ := hi (u 0) (hpos 0 le_rfl) hj hin
    have hinit := hd₀.scaled_le (u := u) (t := 0) (hpos 0 le_rfl)
    have htrace {k : ℕ} := htr.lower (k := k) h.continuous hu hpos (hj.density (hpos 0 le_rfl)) hinit
    have hlow := hb u σ h hu hg hgrad (fun j _ hj'' => htrace (Nat.lt_succ_of_le hj''))
      (hj.mono (Nat.le_succ m)) (hin.mono (Nat.le_succ m))
    have hd (s) (hs : 0 ≤ s) := hp (u s) (hpos s hs)
      ((jets s hs).mono (Nat.le_succ m)) (hlow s hs)
    have htop := hk u σ h hu hg hgrad (htr.mono (le_max_right _ _))
      (fun s hs => (hd s hs).scaled_le (hpos s hs))
      (fun v => (hinit v).trans (le_max_left _ _))
      (fun s hs => hq u σ h hu s hs (hg s hs.le) (hgrad s hs.le)
        (fun j hj' => (hd s hs.le).tuple j hj'.le))
      (fun s hs => hr u σ h hu s hs (hg s hs.le) (hgrad s hs.le)
        (fun j hj' => (hd s hs.le).tuple j (Nat.le_of_lt_succ hj'))) t ht
    exact log_bounds_step hP.le hB.le (sqrt_nonneg K) (hpos t ht) (jets t ht)
      (hlow t ht) (hd t ht) (top_of_scaled hK.le (hpos t ht) htop)

end FengWangKac.Ordered
