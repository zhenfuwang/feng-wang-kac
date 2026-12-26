import FengWangKac.SharpRadialFlux
import FengWangKac.SharpDual

/-!
# Selecting pairs without changing either conserved mode

Discard a pair only if both endpoints are crowded. Each other row is
unchanged. On a crowded row, choose the smallest retained partner
above half the pivot scale. Its own noncrowding inequality controls
the whole sum over these partners.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped InnerProductSpace Classical

namespace FengWangKac.Sharp

variable {N : ℕ} {L K G H B R : ℝ} {f : Velocity → ℝ}

theorem retained_tail (hL : 0 < L) (V : Configuration N) (i : Fin N) :
    bracket (V i) * (∑ j, if crowded L V j then 0 else
      velocityTailEnergy (bracket (V i)/2) (V j)) ≤ 2 * L * N := by
  let x := bracket (V i)
  let S := univ.filter (fun j => ¬crowded L V j ∧ x/2 < bracket (V j))
  by_cases hs : S.Nonempty
  · obtain ⟨k,hk,hmin⟩ := S.exists_min_image (fun j => bracket (V j)) hs
    obtain ⟨hn,hx⟩ := (mem_filter.mp hk).2
    have ht : (∑ j, if crowded L V j then 0 else velocityTailEnergy (x/2) (V j)) ≤
        velocityTailSum (bracket (V k)/2) V := by
      refine sum_le_sum fun j _ => ?_
      by_cases hc : crowded L V j
      · rw [if_pos hc]
        exact velocityTailEnergy_nonneg _ _
      rw [if_neg hc]
      by_cases hy : x/2 < bracket (V j)
      · have hy' := hmin j (mem_filter.mpr ⟨mem_univ _,hc,hy⟩)
        have hk' : bracket (V k)/2 < bracket (V j) := by linarith [bracket_pos (V k)]
        simp only [velocityTailEnergy,if_pos hy,if_pos hk',le_refl]
      rw [velocityTailEnergy,if_neg hy]
      exact velocityTailEnergy_nonneg _ _
    refine (mul_le_mul_of_nonneg_left ht (bracket_pos _).le).trans ?_
    have hx' : bracket (V i) ≤ 2 * bracket (V k) := by change bracket (V i)/2 < _ at hx; linarith
    have hn' : bracket (V k) * velocityTailSum (bracket (V k)/2) V ≤ L * N :=
      le_of_not_gt hn
    exact (mul_le_mul_of_nonneg_right hx' (velocityTailSum_nonneg _ _)).trans
      (by linarith only [hn'])
  · have hz (j : Fin N) : (if crowded L V j then 0 else
        velocityTailEnergy (bracket (V i)/2) (V j)) = 0 := by
      split_ifs with hj
      · rfl
      rw [velocityTailEnergy,if_neg (show ¬bracket (V i)/2 < bracket (V j) from
        fun hy => hs ⟨j,mem_filter.mpr ⟨mem_univ _,hj,hy⟩⟩)]
    simp only [hz,sum_const_zero,mul_zero]
    positivity

def retained (L : ℝ) (f : Velocity → ℝ) (R : ℝ) (V : Configuration N) (i j : Fin N) :=
  if crowded L V i ∧ crowded L V j then (0 : Velocity) else smallFlux f R (V i) (V j)

def selectedTest (L : ℝ) (f : Velocity → ℝ) (R : ℝ) (V : Configuration N) (i : Fin N) :=
  (N:ℝ)⁻¹ • (∑ j, retained L f R V i j) - smallMeanFlux f R (V i)

theorem selected_eq {V : Configuration N} {i : Fin N} (hi : ¬crowded L V i) :
    selectedTest L f R V i = smallFluxTest f R V i := by
  simp [selectedTest,retained,hi,smallFluxTest,defectTest]

end FengWangKac.Sharp
