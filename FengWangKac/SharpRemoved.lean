import FengWangKac.SharpSelected
import FengWangKac.FluxTailPair

/-!
# Cost of discarding crowded pairs

We charge the discarded energy only once. Pairwise Young's inequality
gives the collision form plus the product of total energy and crowded
energy. Antisymmetry and tangency preserve the affine component.
-/

noncomputable section
open Finset Real
open scoped InnerProductSpace Classical

namespace FengWangKac.Sharp

variable {N : ℕ} {L K G H R ε : ℝ} {f : Velocity → ℝ}

def removed (L : ℝ) (f : Velocity → ℝ) (R : ℝ) (V : Configuration N) (i j : Fin N) :=
  if crowded L V i ∧ crowded L V j then smallFlux f R (V i) (V j) else 0

theorem removed_young (h : FluxBounds f G H) (hε : 0 < ε) (L R : ℝ)
    (V p : Configuration N) (i j : Fin N) :
    -⟪p i - p j,removed L f R V i j⟫_ℝ ≤ ε * pairCost V p i j +
      tailPairConstant G H ε * (if crowded L V i then bracket (V i)^2 else 0) * bracket (V j)^2 := by
  have hh := h.tailPairConstant_nonneg hε
  have hc : 0 ≤ pairCost V p i j := coulomb_nonneg _ _
  unfold removed
  split_ifs with hm hi
  · let v := V i
    let w := V j
    have h₀ := mul_nonneg (fluxCutoff_nonneg R v) (fluxCutoff_nonneg R w)
    have h₁ := mul_le_one₀ (fluxCutoff_le_one R v) (fluxCutoff_nonneg R w) (fluxCutoff_le_one R w)
    rw [smallFlux,real_inner_smul_right,← mul_neg]
    have hd : 1 ≤ bracket v + bracket w := by linarith [bracket_ge_one v,bracket_ge_one w]
    have he := (h.pair_energy_le v w).trans (div_le_self
      (by have := h.gradient_nonneg; have := h.hessian_nonneg; positivity) hd)
    refine (mul_le_mul_of_nonneg_left
      (coulomb_young hε (v-w) (p i - p j) (logGradient f v - logGradient f w)) h₀).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_of_le_one_left (mul_nonneg hε.le hc) h₁) ?_
    rw [← mul_div_assoc]
    have hu := (le_abs_self _).trans he
    have ht := (mul_le_mul_of_nonneg_left hu h₀).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans he) h₁)
    refine (div_le_div_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 4*ε)).trans_eq ?_
    unfold tailPairConstant v w
    ring
  · exact (hi hm.1).elim
  all_goals simp only [inner_zero_right,neg_zero]; positivity

theorem removed_cost (h : FluxBounds f G H) (hε : 0 < ε) (L R : ℝ) (hN : 0 < N)
    {V : Configuration N} (hv : V ∈ lowEnergy K N) (p : Configuration N) :
    (∑ i, ∑ j, -⟪p i - p j,removed L f R V i j⟫_ℝ) / (2*N) ≤
      ε * collisionForm V p + (tailPairConstant G H ε * K / 2) * crowdedEnergy L V := by
  have hn : 0 < (N:ℝ) := by positivity
  have hp := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    removed_young h hε L R V p i j
  have hh := h.tailPairConstant_nonneg hε
  have ht := crowdedEnergy_nonneg L V
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hp
  rw [collisionForm_ordered]
  refine (div_le_div_of_nonneg_right hp (by positivity : (0:ℝ) ≤ 2*N)).trans ?_
  have hh' := mul_le_mul_of_nonneg_left (show energy V ≤ K*N from hv) (mul_nonneg hh ht)
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl hh') (by positivity :
    (0:ℝ) ≤ 2*N)).trans_eq ?_
  field_simp

end FengWangKac.Sharp
