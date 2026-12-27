import FengWangKac.BoltzmannSignIntegrated
import FengWangKac.BoltzmannRowVariance

/-! # Localization of exchanges in the space of rows -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def HasRows (μ : Measure α) (H : α × α → ℝ) (x : Fin n → α) :=
  ∀ i, MemLp (fun y => H (x i,y)) 2 μ

omit [IsProbabilityMeasure μ] in
theorem HasRows.sum {x : Fin n → α} (hx : HasRows μ H x) :
    MemLp (rowSum H x) 2 μ :=
  memLp_finset_sum univ (f := fun i y => H (x i,y)) fun i _ => hx i

def rowDifference (μ : Measure α) (H : α × α → ℝ) (z : Copies n α) :=
  ∫ y, (rowSum H z.1 y - rowSum H z.2 y)^2 ∂μ

theorem Centered.rowDifference_meas (hc : Centered μ H) :
    Measurable (rowDifference (n := n) μ H) := by
  have hm : Measurable (fun p : Copies n α × α =>
      (rowSum H p.1.1 p.2 - rowSum H p.1.2 p.2)^2) :=
    ((hc.rowSum_meas.comp (measurable_fst.fst.prodMk measurable_snd)).sub
      (hc.rowSum_meas.comp (measurable_fst.snd.prodMk measurable_snd))).pow_const 2
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure μ] in
theorem square_sub {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ y, (f y - g y)^2 ∂μ) ≤ 2*((∫ y, f y^2 ∂μ) + ∫ y, g y^2 ∂μ) := by
  rw [← integral_add hf.integrable_sq hg.integrable_sq,← integral_const_mul]
  refine integral_mono (hf.sub hg).integrable_sq
    ((hf.integrable_sq.add hg.integrable_sq).const_mul 2) fun y => ?_
  change (f y - g y)^2 ≤ 2*(f y^2 + g y^2)
  nlinarith only [sq_nonneg (f y + g y)]

omit [IsProbabilityMeasure μ] in
theorem row_swap (z : Copies n α) (hx : HasRows μ H z.1) (hy : HasRows μ H z.2)
    (h₁ : ∑ i, rowSquare μ H (z.1 i) ≤ A) (h₂ : ∑ i, rowSquare μ H (z.2 i) ≤ A)
    (ht : 0 ≤ t) (he : 32*t*A ≤ 1) :
    avg (fun x => exp (2*t * rowDifference μ H (Sharp.Ghost.exchange x z))) ≤ exp (1/2) := by
  let u := fun i y => H (z.1 i,y) - H (z.2 i,y)
  have hi (i) : MemLp (u i) 2 μ := (hx i).sub (hy i)
  have hs : (∑ i, ∫ y, u i y ^ 2 ∂μ) ≤ 4*A := by
    refine (sum_le_sum (s := univ) (fun i _ => square_sub (hx i) (hy i))).trans ?_
    rw [← mul_sum,sum_add_distrib]
    unfold rowSquare at h₁ h₂
    linarith only [h₁,h₂]
  have hh : 4*(2*t)*(∑ i, ∫ y, u i y ^ 2 ∂μ) ≤ 1 := by
    linarith only [he,mul_le_mul_of_nonneg_left hs ht]
  have hd (x : Mask n) (y : α) :
      rowSum H (Sharp.Ghost.exchange x z).1 y - rowSum H (Sharp.Ghost.exchange x z).2 y =
        ∑ i, sign i x * u i y := difference_swap (fun w => H (w,y)) z x
  simp_rw [rowDifference,hd]
  exact sign_integral_square hi (by positivity) hh

end FengWangKac.Boltzmann.Sums
