import FengWangKac.FluxTailPair
import FengWangKac.ParallelFlux

/-!
# Coarse estimate for the pair term in Lemma 5.6

Coulomb positivity absorbs an arbitrary fraction of the dissipation. The
quadratic remainder sums to the square of the total energy. No lower bound
on the covariance or pair separations is used.
-/

noncomputable section

open Finset Real
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {G H K R ε C : ℝ}

/-- Signed ordered pair contribution in the small-velocity region. -/
def smallPairTerm (f : Velocity → ℝ) (R : ℝ) (V p : Configuration N) : ℝ :=
  (∑ i, ∑ j, -⟪p i - p j, smallFlux f R (V i) (V j)⟫_ℝ) / (2 * (N : ℝ) ^ 2)

theorem smallPairTerm_symm (f : Velocity → ℝ) (R : ℝ) (V p : Configuration N) :
    smallPairTerm f R V p =
      -(∑ i, ∑ j, ⟪p i, smallFlux f R (V i) (V j)⟫_ℝ) / (N : ℝ) ^ 2 := by
  let d (i j : Fin N) := ⟪p i, smallFlux f R (V i) (V j)⟫_ℝ
  have he (i j : Fin N) :
      -⟪p i - p j, smallFlux f R (V i) (V j)⟫_ℝ = -(d i j + d j i) := by
    rw [inner_sub_left, show d j i = -⟪p j, smallFlux f R (V i) (V j)⟫_ℝ by
      unfold d
      rw [smallFlux_swap f R (V i) (V j), inner_neg_right]]
    rfl
  have hs : (∑ i, ∑ j, d j i) = ∑ i, ∑ j, d i j := sum_comm
  simp only [smallPairTerm, he, sum_neg_distrib, sum_add_distrib, hs]
  change -((∑ i, ∑ j, d i j) + _) / _ = -(∑ i, ∑ j, d i j) / _
  ring

private theorem small_pair_young (h : FluxBounds f G H) (hε : 0 < ε) (R : ℝ)
    (v w p : Velocity) :
    -⟪p, smallFlux f R v w⟫_ℝ ≤ ε * ⟪p, coulomb (v-w) p⟫_ℝ +
      tailPairConstant G H ε * (bracket v ^ 2 * bracket w ^ 2) := by
  have hc := mul_nonneg (fluxCutoff_nonneg R v) (fluxCutoff_nonneg R w)
  have hc' : fluxCutoff R v * fluxCutoff R w ≤ 1 :=
    (mul_le_of_le_one_left (fluxCutoff_nonneg R w) (fluxCutoff_le_one R v)).trans
      (fluxCutoff_le_one R w)
  rw [smallFlux, real_inner_smul_right, ← mul_neg]
  refine (mul_le_mul_of_nonneg_left
    (coulomb_young hε (v-w) p (logGradient f v - logGradient f w)) hc).trans ?_
  rw [mul_add]
  refine add_le_add (mul_le_of_le_one_left
    (mul_nonneg hε.le (coulomb_nonneg _ _)) hc') ?_
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  have hvw : 1 ≤ bracket v + bracket w := (bracket_ge_one v).trans
    (le_add_of_nonneg_right (bracket_pos w).le)
  have he := ((le_abs_self _).trans (h.pair_energy_le v w)).trans
    (div_le_self (by positivity) hvw)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by positivity :
    0 ≤ 4 * ε)) hc).trans ?_
  refine (mul_le_of_le_one_left (by positivity) hc').trans_eq ?_
  unfold tailPairConstant
  ring

theorem FluxBounds.smallPairTerm_le (h : FluxBounds f G H) (hN : 0 < N)
    (hε : 0 < ε) (R : ℝ) {V : Configuration N} (hv : V ∈ lowEnergy K N)
    (p : Configuration N) :
    smallPairTerm f R V p ≤ ε * (collisionForm V p / N) +
      tailPairConstant G H ε * K ^ 2 / 2 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp : (∑ i, ∑ j, -⟪p i - p j, smallFlux f R (V i) (V j)⟫_ℝ) ≤
      ∑ i, ∑ j, (ε * pairCost V p i j + tailPairConstant G H ε *
        (bracket (V i) ^ 2 * bracket (V j) ^ 2)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => small_pair_young h hε R _ _ _
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hp
  have he : energy V ≤ K * N := hv
  have hsq := pow_le_pow_left₀ (hn.le.trans (energy_ge_count V)) he 2
  have hc := h.tailPairConstant_nonneg hε
  have hb := mul_le_mul_of_nonneg_left hsq hc
  rw [sq (energy V), energy] at hb
  rw [smallPairTerm, collisionForm_ordered]
  refine (div_le_div_of_nonneg_right (hp.trans (add_le_add le_rfl hb))
    (by positivity : 0 ≤ 2 * (N : ℝ) ^ 2)).trans_eq ?_
  field_simp

theorem sum_bracket_lowEnergy {V : Configuration N} (hK : 0 ≤ K)
    (hv : V ∈ lowEnergy K N) :
    ∑ i, bracket (V i) ≤ √K * N := by
  have h₁ := sum_mul_sq_le_sq_mul_sq univ (fun i => bracket (V i)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
  refine le_of_sq_le_sq (h₁.trans ?_) (by positivity)
  rw [mul_pow, sq_sqrt hK]
  have he : energy V ≤ K * N := hv
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans_eq (by ring)

theorem small_mean_lowEnergy (hN : 0 < N) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hψ : ∀ v, |smallMeanDefect f R v| ≤ C * bracket v)
    {V : Configuration N} (hv : V ∈ lowEnergy K N) :
    -(∑ i, smallMeanDefect f R (V i)) / N ≤ C * √K := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [div_le_iff₀ hn, ← sum_neg_distrib, mul_assoc]
  have hs := sum_le_sum (s := univ) fun i _ => (neg_le_abs _).trans (hψ (V i))
  rw [← mul_sum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (sum_bracket_lowEnergy hK hv) hC)

end FengWangKac
