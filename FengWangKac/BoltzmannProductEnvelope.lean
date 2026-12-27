import FengWangKac.BoltzmannRowEnvelope
import FengWangKac.BoltzmannLocalizedQuadratic

/-! # From a product majorant to row, total and pooled square bounds -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}

def ProductBound (H : α × α → ℝ) (g : α → ℝ) := ∀ x y, |H (x,y)| ≤ g x * g y

namespace ProductBound

omit [MeasurableSpace α] in
theorem sq (h : ProductBound H g) (x y : α) : H (x,y)^2 ≤ g x ^ 2 * g y ^ 2 := by
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h x y) 2

omit [IsProbabilityMeasure μ] in
theorem row (h : ProductBound H g) (hm : Measurable H)
    (he : Expected μ (fun z => g z^2) A) (x : α) :
    Expected μ (fun y => H (x,y)^2) (g x^2 * A) :=
  (he.scale (sq_nonneg (g x))).mono
    ((hm.comp (measurable_const.prodMk measurable_id)).pow_const 2)
    (fun _ => sq_nonneg _) (h.sq x)

theorem total (h : ProductBound H g) (hm : Measurable H)
    (he : Expected μ (fun z => g z^2) A) :
    Expected (μ.prod μ) (fun z => H z^2) (A^2) := by
  have hi : Expected (μ.prod μ) (fun z => g z.1^2 * g z.2^2) (A^2) := by
    refine ⟨he.integrable.mul_prod he.integrable,?_⟩
    rw [integral_prod_mul (fun x => g x ^ 2) (fun x => g x ^ 2),← pow_two]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) he.le 2
  exact hi.mono (hm.pow_const 2) (fun _ => sq_nonneg _) (fun z => h.sq z.1 z.2)

omit [MeasurableSpace α] in
theorem pool_bound (h : ProductBound H g) {x y : Fin n → α}
    (hx : ∑ i, g (x i)^2 ≤ B) (hy : ∑ i, g (y i)^2 ≤ B) :
    pool H (x,y) ≤ 4*B^2 := by
  let v := fun i => g (x i)^2 + g (y i)^2
  have hn (i) : 0 ≤ v i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv : ∑ i, v i ≤ 2*B := by
    unfold v
    rw [sum_add_distrib,two_mul]
    exact add_le_add hx hy
  have hu : (∑ i, ∑ j, v i * v j) ≤ 4 * B^2 := by
    simp only [← mul_sum,← sum_mul,← pow_two]
    exact (pow_le_pow_left₀ (sum_nonneg (fun i _ => hn i)) hv 2).trans_eq (by ring)
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) hu
  split
  · unfold poolEntry
    refine (add_le_add (add_le_add (add_le_add (h.sq _ _) (h.sq _ _)) (h.sq _ _))
      (h.sq _ _)).trans_eq ?_
    dsimp [v]
    ring
  exact mul_nonneg (hn i) (hn j)

end ProductBound

end FengWangKac.Boltzmann.Sums
