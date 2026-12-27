import FengWangKac.BoltzmannJointWeight

/-! # Exponential control by expanding the product of one-site majorants -/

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

omit [IsProbabilityMeasure ν] in
theorem Joint.expansion (hj : Joint ν g p A) (ht : 0 ≤ t) :
    Expected ν (fun X => ∏ i, (1+t*g (X i)^p)) ((1+t*A)^n) := by
  have h (I : Finset (Fin n)) (_ : I ∈ univ.powerset) := (hj I).scale (pow_nonneg ht I.card)
  have hh := Expected.sum (b := fun I => t^I.card * A^I.card)
    (u := fun I (X : Fin n → α) => t^I.card * ∏ i ∈ I, g (X i)^p) (univ : Finset (Fin n)).powerset h
  have he : (∑ I ∈ (univ : Finset (Fin n)).powerset, t^I.card * A^I.card) = (1+t*A)^n := by
    have hv := prod_one_add (f := fun _ : Fin n => t*A) univ
    simpa only [prod_const,mul_pow,card_univ,Fintype.card_fin] using hv.symm
  rw [he] at hh
  simpa only [prod_one_add,prod_mul_distrib,prod_const] using hh

omit [IsProbabilityMeasure ν] in
theorem Joint.product (hj : Joint ν g p A) (hA : 0 ≤ A) (ht : 0 ≤ t) :
    Expected ν (fun X => ∏ i, (1+t*g (X i)^p)) (exp (n*(t*A))) := by
  refine (hj.expansion ht).trans ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _

theorem exp_half (hx : 0 ≤ a) (hx' : a ≤ 1) : exp (a/2) ≤ 1+a := by
  have h : a/2 < 1 := by linarith
  apply (Real.exp_bound_div_one_sub_of_interval (by positivity) h).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-a/2)]
  nlinarith only [hx,hx']

end FengWangKac.Boltzmann.Sums
