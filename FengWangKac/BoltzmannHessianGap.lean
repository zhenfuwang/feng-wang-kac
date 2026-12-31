import FengWangKac.BoltzmannHessianSpectral

/-! # Quantitative spectral defect for an arbitrary test frame -/

noncomputable section
open Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.Boltzmann.Fisher.Hessian

variable {p t a b : ℝ} {H K : Hess} {e u d : Axes} {q k l : coeff} {i j : Fin 3}

/-- The squared Hilbert-Schmidt distance between two diagonal specifications,
with eigenvalues raised to the power p/2 before taking the distance. -/
def distance (p : ℝ) (e : Axes) (q : coeff) (u : Axes) (k : coeff) : ℝ :=
  ∑ j, ∑ i, ⟪e i,u j⟫_ℝ^2 * (q i^(p/2) - k j^(p/2))^2

theorem distance_nonneg (p : ℝ) (e : Axes) (q : coeff) (u : Axes) (k : coeff) :
    0 ≤ distance p e q u k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem Diagonal.value_eq (hd : Diagonal H e) (hu : Orthonormal ℝ u) (k : coeff) (p : ℝ) :
    value p u k H = ∑ j, ∑ i, ⟪e i,u j⟫_ℝ^2 * term p (k j) (H (e i) (e i)) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [term,hd.rep]
  simp only [term,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,overlap_one hd.ortho hu,
    one_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem score_eq_sum (H : Hess) (he : Orthonormal ℝ e) (hu : Orthonormal ℝ u) (p : ℝ) :
    score p H e = ∑ j, ∑ i, ⟪e i,u j⟫_ℝ^2 * (clip H e i)^p := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  simp_rw [real_inner_comm _ (e i),overlap_one hu he,one_mul]

theorem Diagonal.cost (hd : Diagonal H e) (hu : Orthonormal ℝ u) (hk : ∀ i, 0 ≤ k i)
    (hp : 1 < p) (hp' : p ≤ 2) :
    (p-1) * distance p e (clip H e) u k ≤ phi p H - value p u k H := by
  refine le_trans ?_ (sub_le_sub (score_le_phi (one_pos.trans hp).le H hd.ortho) le_rfl)
  rw [score_eq_sum H hd.ortho hu,hd.value_eq hu]
  simp only [distance,Finset.mul_sum,← Finset.sum_sub_distrib,← mul_sub]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scalar_cost hp hp' (hk j) _) (sq_nonneg _)

end FengWangKac.Boltzmann.Fisher.Hessian
