import FengWangKac.SharpAdmissible
import FengWangKac.SharpRetained

/-!
# Deterministic estimates for the selected flux

The ordinary estimate uses the energy of the entire configuration.
At a crowded label the radial component uses the smaller energy
budget of the retained partners.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped InnerProductSpace Classical

namespace FengWangKac.Sharp

variable {N : ℕ} {L K G H B R : ℝ} {f : Velocity → ℝ} {V : Configuration N}

theorem selected_norm (hN : 0 < N) (he : V ∈ lowEnergy K N)
    (h : FluxBounds f G H) (hb : RadialBound f G H R B) (hB : 0 < B)
    (hm : ∀ v, ‖smallMeanFlux f R v‖ ≤ B) (L : ℝ) (i : Fin N) :
    ‖selectedTest L f R V i‖ ≤ B * K + B := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht (j : Fin N) : ‖retained L f R V i j‖ ≤ B * bracket (V j)^2 := by
    rw [retained]
    split
    · rw [norm_zero]
      positivity
    exact (h.smallFlux_right _ _ _).trans (mul_le_mul_of_nonneg_right hb.coeff (sq_nonneg _))
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hm _))
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => ht j)).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (show energy V ≤ K*N from he) hB.le).trans_eq (by ring)

theorem selected_radial (hN : 0 < N) (he : V ∈ lowEnergy K N)
    (h : FluxBounds f G H) (hb : RadialBound f G H R B) (hB : 0 < B)
    (hL : 0 < L) {i : Fin N} (hi : crowded L V i) :
    |⟪V i,selectedTest L f R V i⟫_ℝ| ≤ 2*B*(K+2*L) + 2*B := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let y (j : Fin N) := if crowded L V j then 0 else velocityTailEnergy (bracket (V i)/2) (V j)
  have ht (j : Fin N) : |⟪V i,retained L f R V i j⟫_ℝ| ≤
      2*B*(bracket (V j)^2 + bracket (V i)*y j) + B := by
    by_cases hj : crowded L V j
    · simp only [retained,if_pos (And.intro hi hj),inner_zero_right,abs_zero,y,if_pos hj,
        mul_zero,add_zero]
      positivity
    rw [retained,if_neg (fun h => hj h.2)]
    have hh := (radial_bound h hb (V i) (V j)).2.2
    rw [radialTest,centeredSmallFlux,inner_sub_right] at hh
    unfold y
    rw [if_neg hj]
    apply le_trans _ (add_le_add hh (hb.mean (V i)))
    simpa only [sub_add_cancel] using abs_add_le
      (⟪V i,smallFlux f R (V i) (V j)⟫_ℝ - ⟪V i,smallMeanFlux f R (V i)⟫_ℝ)
      ⟪V i,smallMeanFlux f R (V i)⟫_ℝ
  rw [selectedTest,inner_sub_right,real_inner_smul_right,inner_sum]
  have hz := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun j _ => ht j)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hz
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (inv_pos.mpr hn).le]
  have hv := mul_le_mul_of_nonneg_left
    (add_le_add (show energy V ≤ K*N from he) (retained_tail hL V i))
    (show 0 ≤ 2*B by positivity)
  have hw : (N:ℝ)⁻¹ * |∑ j, ⟪V i,retained L f R V i j⟫_ℝ| ≤
      2*B*(K+2*L) + B := by
    rw [inv_mul_le_iff₀ hn]
    exact hz.trans ((add_le_add hv le_rfl).trans_eq (by ring))
  linarith only [hw,hb.mean (V i)]

end FengWangKac.Sharp
