import FengWangKac.SharpDifferenceBudget

/-! # Uniform short distance estimates for the relative score -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.Balance
open Difference

variable {r : ℕ} {l L c Q t η : ℝ}

theorem differences (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c) (hQ : 0 < Q)
    (hr : 0 < r) (ht : 0 < t) (hrt : r ≤ 2*t)
    (hη : 0 < η) (he : η ≤ 1/2) (he' : η < 1/(100*t)) :
    ∃ K ≥ (1:ℝ), ∃ n₀, Differences l L G H c Q η K r n₀ := by
  obtain ⟨q,hq,hq'⟩ := pick_order hη
  have hp : 0 < q := by omega
  obtain ⟨C,hC,hc'⟩ := control hl hL G H hc hQ hp
  obtain ⟨n₀,hn₀⟩ := pick_scale hη he hq hq' hC
  obtain ⟨A,hA,ha⟩ := sample_fourth hl hL G H hc hQ
  obtain ⟨D,hD,hi⟩ := local_difference hp
  let Z := majorCost c Q C D (scoreCost c Q A q) q
  have hz : 0 ≤ Z := majorCost_nonneg hQ.le (scoreCost_pos hQ hA c q).le _ _ _ _
  have hk : Z ≤ (1+Z)^2 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by decide))
  refine ⟨1+Z,by linarith,n₀,?_⟩
  intro n hn hm x hx
  have a : Scale q n x.now.h (factor n η) C := by rw [hx]; exact hn₀ n hn hm
  have b := hc' x _ a.growth a.inv_power
  exact sample_bound hc hQ hA (ha x) hn hx a b hD hi hr ht hrt he' hk

end FengWangKac.Sharp.Balance
