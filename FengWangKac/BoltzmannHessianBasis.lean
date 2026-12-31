import FengWangKac.BoltzmannHessianGap

/-! # Independence of the spectral deficit from the choice of maximizers -/

noncomputable section
open Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.Boltzmann.Fisher.Hessian

variable {p t a b : ℝ} {H K : Hess} {e u d : Axes} {q k l : coeff} {i j : Fin 3}

theorem Diagonal.overlap (hd : Diagonal H e) (hm : Maximizer p H u k)
    (hp : 1 < p) (hp' : p ≤ 2) {i j : Fin 3} (hne : ⟪e i,u j⟫_ℝ ≠ 0) :
    (clip H e i)^(p/2) = (k j)^(p/2) := by
  have h := hd.cost hm.ortho hm.nonneg hp hp'
  rw [hm.eq,sub_self] at h
  have hz := nonpos_of_mul_nonpos_right h (sub_pos.mpr hp)
  unfold distance at hz
  have haux (j : Fin 3) (i : Fin 3) :
      0 ≤ ⟪e i,u j⟫_ℝ^2 * (clip H e i ^ (p / 2) - k j ^ (p / 2)) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ht := (Finset.single_le_sum (fun i _ => haux j i) (Finset.mem_univ i)).trans
    ((Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => haux j i)
      (Finset.mem_univ j)).trans hz)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right ht (sq_pos_of_ne_zero hne)) (sq_nonneg _)))

theorem crossed (he : Orthonormal ℝ e) (x y : Velocity) :
    ∑ i, ⟪x,e i⟫_ℝ * ⟪e i,y⟫_ℝ = ⟪x,y⟫_ℝ := by
  obtain ⟨b,rfl⟩ := basis_of_axes he
  exact b.sum_inner_mul_inner x y

theorem transfer_weights (he : Orthonormal ℝ e) (hu : Orthonormal ℝ u)
    (h : ∀ i j, ⟪e i,u j⟫_ℝ ≠ 0 → q i = k j) (x : Velocity) :
    (∑ i, ⟪e i,x⟫_ℝ^2 * q i) = ∑ j, ⟪u j,x⟫_ℝ^2 * k j := by
  calc
    _ = ∑ i, ∑ j, ⟪e i,x⟫_ℝ * q i * (⟪e i,u j⟫_ℝ * ⟪u j,x⟫_ℝ) := by
      simp only [← Finset.mul_sum,crossed hu]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, ∑ i, ⟪u j,x⟫_ℝ * k j * (⟪u j,e i⟫_ℝ * ⟪e i,x⟫_ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (e i) (u j)]
      by_cases hz : ⟪e i,u j⟫_ℝ = 0
      · rw [hz]; ring
      rw [h i j hz]
      ring
    _ = _ := by
      simp only [← Finset.mul_sum,crossed he]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem Maximizer.distance_bound (hm : Maximizer p H e q) (hu : Orthonormal ℝ u)
    (hk : ∀ i, 0 ≤ k i) (hp : 1 < p) (hp' : p ≤ 2) :
    (p-1) * distance p e q u k ≤ phi p H - value p u k H := by
  obtain ⟨d,hd⟩ := diagonal_exists H
  have he : distance p d (clip H d) u k = distance p e q u k := by
    apply Finset.sum_congr rfl
    intro j _
    apply transfer_weights hd.ortho hm.ortho
    intro i l hne
    rw [hd.overlap hm hp hp' hne]
  rw [← he]
  exact hd.cost hu hk hp hp'

end FengWangKac.Boltzmann.Fisher.Hessian
