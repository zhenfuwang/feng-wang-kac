import FengWangKac.SharpSmoothLocalFirst

/-!
# A uniform reduction for the first label

The power moment controls all particle counts below the fixed threshold.
For the remaining counts we construct the auxiliary solution at the
prescribed radius and apply the transfer lemma.
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp

variable {l L p M η D : ℝ}

theorem first_of_smoothed (hl : 0 < l) (hL : 0 < L) (G H : ℝ)
    (hp : 1 < p) (hp' : p ≤ 2) (hM : 0 < M) (hη : 0 < η) (hD : 0 ≤ D) (n₀ : ℕ) :
    ∃ K > (0:ℝ), ∀ u T, Reference l L G H u → AllPowers u T p M →
      SmoothFirstBound u T η D n₀ → FirstBound u T K := by
  obtain ⟨_,_,B,hB,C,hC,h⟩ := transfer_estimate hl hL G H hp hp' hM
  let K := firstConstant B C D η
  let J := (n₀:ℝ)^2 * (M / (p-1))
  have hK : 0 < K := by unfold K firstConstant; positivity
  refine ⟨max K J,hK.trans_le (le_max_left _ _),?_⟩
  intro u T hu ha hs n hn F hF h₀ t ht
  obtain ⟨_,_,_,hx⟩ := (ha hn F hF).1 h₀
  rcases lt_or_ge n n₀ with hsmall|hlarge
  · have hw := transfer_law hl hL hn (hu.profile 0 le_rfl) (hu.diff 0 le_rfl).continuous
      (hu.profile t ht.1) (hu.diff t ht.1).continuous hF h₀ ht.1
    exact (first_small hn hsmall hp hM.le (hu.profile t ht.1).toPositiveDensity hw
      (hx.moments t ht).1 (hx.moments t ht).2).trans
      (div_le_div_of_nonneg_right (le_max_right K J) (sq_nonneg _))
  have hh := smoothingRadius_pos hn η
  have hh' := smoothingRadius_le_one hn hη.le
  have hb := smoothingRadius_budget hn hη.le
  obtain ⟨P,hP,h₁,_⟩ := hu.smooth_solution hh hh' hn
  have hq : P 0 =ᵐ[volume] tensorDensity (smooth (smoothingRadius n η) (u 0)) :=
    Filter.EventuallyEq.of_eq h₁
  obtain ⟨_,_,_,hy⟩ := (ha hn P hP).2 _ hh hh' hb hq
  have hv := h u hu hn hh hh' hb hF hP h₀ hq hx hy t ht
  exact (hv.remove hη hB.le hC.le (hs hn hlarge P hP hq t ht)).trans
    (div_le_div_of_nonneg_right (le_max_left K J) (sq_nonneg _))

end FengWangKac.Sharp
