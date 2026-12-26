import FengWangKac.SharpSelected

/-!
# Squared dual norm of the selected test

Noncrowded rows use the two conditional estimates with the true energy
weights. Crowded rows cost a constant times their energy.
-/

noncomputable section
open Finset Real
open scoped InnerProductSpace Classical

namespace FengWangKac.Sharp

variable {N : ℕ} {L K G H B R b r : ℝ} {f : Velocity → ℝ} {V : Configuration N}

def rowCost (B K L : ℝ) := (B*K+B)^2 + (2*B*(K+2*L)+2*B)^2

theorem rowCost_nonneg (B K L : ℝ) : 0 ≤ rowCost B K L :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem selected_dual (hN : 0 < N) (he : V ∈ lowEnergy K N)
    (h : FluxBounds f G H) (hF : RadialBound f G H R B) (hB : 0 < B)
    (hm : ∀ v, ‖smallMeanFlux f R v‖ ≤ B) (hK : 0 < K) (hL : 0 < L)
    (hb : 0 < b) (hr : 0 < r) :
    (∑ i, dualSq (V i) (selectedTest L f R V i)) ≤
      dualControl K L b r f R V + rowCost B K L * crowdedEnergy L V := by
  refine le_trans ?_ (add_le_add (controlled_labels hN hK hb hr f R L he) le_rfl)
  rw [crowdedEnergy,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : crowded L V i
  · rw [if_pos hi,if_pos hi,zero_add,dualSq,mul_comm (rowCost _ _ _)]
    have hu := pow_le_pow_left₀ (norm_nonneg _) (selected_norm hN he h hF hB hm L i) 2
    have hv := pow_le_pow_left₀ (abs_nonneg _) (selected_radial hN he h hF hB hL hi) 2
    rw [sq_abs] at hv
    exact mul_le_mul (le_self_pow₀ (bracket_ge_one _) (by decide)) (add_le_add hu hv)
      (by positivity) (sq_nonneg _)
  rw [if_neg hi, if_neg hi, mul_zero,add_zero,selected_eq hi]

end FengWangKac.Sharp
