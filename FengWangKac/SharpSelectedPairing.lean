import FengWangKac.SharpRemoved

/-!
# The projected pairing after symmetric selection

For the discarded pairs, tangency kills the dilation component, and
antisymmetry reduces the sum to a pairing against a difference.
-/

noncomputable section
open Finset Real
open scoped InnerProductSpace Classical

namespace FengWangKac.Sharp

variable {N : ℕ} (V p : Configuration N) (f : Velocity → ℝ) (R L : ℝ)

theorem removed_swap (i j : Fin N) :
    removed L f R V j i = -removed L f R V i j := by
  simp only [removed,and_comm]
  split
  · exact smallFlux_swap _ _ _ _
  · rw [neg_zero]

theorem removed_projection (i j : Fin N) :
    ⟪projected (particleWeights V) V p i - projected (particleWeights V) V p j,
      removed L f R V i j⟫_ℝ = ⟪p i - p j,removed L f R V i j⟫_ℝ := by
  unfold removed
  split
  · simp only [projected_apply,inner_sub_left,real_inner_smul_left,smallFlux_radial f R (V i) (V j)]
    ring
  · simp

theorem removed_sum :
    (∑ i, ∑ j, -⟪p i - p j,removed L f R V i j⟫_ℝ) =
      -2 * ∑ i, ∑ j, ⟪projected (particleWeights V) V p i, removed L f R V i j⟫_ℝ := by
  let q := projected (particleWeights V) V p
  have hh : (∑ i, ∑ j, ⟪q j, removed L f R V i j⟫_ℝ) =
      - ∑ i, ∑ j, ⟪q i, removed L f R V i j⟫_ℝ := by
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [removed_swap V f R L i j,inner_neg_right]
  simp only [← removed_projection V p f R L,inner_sub_left,sum_neg_distrib,sum_sub_distrib]
  unfold q at hh
  rw [hh]
  ring

theorem selected_split (i : Fin N) :
    smallFluxTest f R V i = selectedTest L f R V i + (N:ℝ)⁻¹ • ∑ j, removed L f R V i j := by
  have he : (∑ j, smallFlux f R (V i) (V j)) =
      (∑ j, retained L f R V i j) + ∑ j, removed L f R V i j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold removed retained
    split <;> simp
  rw [smallFluxTest,defectTest,he,smul_add,selectedTest]
  abel

theorem selected_pairing (hN : 0 < N) :
    -(∑ i, ⟪p i,projectedTest V (smallFluxTest f R V) i⟫_ℝ) =
      -(∑ i, ⟪p i,projectedTest V (selectedTest L f R V) i⟫_ℝ) +
      (∑ i, ∑ j, -⟪p i - p j,removed L f R V i j⟫_ℝ) / (2*N) := by
  obtain ⟨h₁,h₂⟩ := projectedTest_pairings V p (smallFluxTest f R V) hN
  obtain ⟨h₃,h₄⟩ := projectedTest_pairings V p (selectedTest L f R V) hN
  rw [h₁,h₂,h₃,h₄,removed_sum]
  simp only [selected_split V f R L,inner_add_right,real_inner_smul_right,inner_sum,
    sum_add_distrib,← mul_sum]
  rw [div_eq_mul_inv,mul_inv]
  ring

end FengWangKac.Sharp
