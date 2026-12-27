import FengWangKac.SharpGroupTest

/-!
# Adding and subtracting centered rows
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : ℕ} {μ : Measure Velocity} [IsProbabilityMeasure μ]
  {R : Configuration N → ℝ} {a A B : ℝ}
  {F G : Velocity × Velocity → E}

structure Estimate (μ : Measure Velocity) (R : Configuration N → ℝ) (a : ℝ)
    (F : Velocity × Velocity → E) (A : ℝ) : Prop where
  meas : StronglyMeasurable F
  row : ∀ y, Integrable (fun x => F (x,y)) μ
  integ : Integrable (weightedRows μ R a F) (law μ N)
  bound : (∫ V, weightedRows μ R a F V ∂law μ N) ≤ A

omit [IsProbabilityMeasure μ] in
theorem normalized_add
    (hF : ∀ y, Integrable (fun x => F (x,y)) μ)
    (hG : ∀ y, Integrable (fun x => G (x,y)) μ) (V : Configuration N) :
    normalized (centeredRows μ (F+G) V) ≤
    2 * (normalized (centeredRows μ F V) + normalized (centeredRows μ G V)) := by
  have he (i j : Fin N) : centeredRows μ (F+G) V i j =
      centeredRows μ F V i j + centeredRows μ G V i j := by
    simp only [centeredRows,Pi.add_apply,integral_add (hF _) (hG _)]
    abel
  unfold normalized allRows
  rw [← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp_rw [he,sum_add_distrib]
  have hs (x y : E) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖x‖-‖y‖)])
  exact hs _ _

theorem Estimate.add (hF : Estimate μ R a F A) (hG : Estimate μ R a G B)
    (hr : Measurable R) (hp : 0 ≤ᵐ[law μ N] R) : Estimate μ R a (F+G) (2*(A+B)) := by
  have hm := hF.meas.add hG.meas
  have hu := ((hr.pow_const a).mul measurable_inverseCube).mul
    (normalized_measurable (μ := μ) hm N)
  have ha : ∀ᵐ V ∂law μ N, 0 ≤ weightedRows μ R a (F+G) V ∧
      weightedRows μ R a (F+G) V ≤
        2 * (weightedRows μ R a F V + weightedRows μ R a G V) := by
    filter_upwards [hp] with V hv
    have hs := mul_nonneg (Real.rpow_nonneg hv a) (inverseCube_nonneg V)
    refine ⟨mul_nonneg hs (normalized_nonneg _),?_⟩
    exact (mul_le_mul_of_nonneg_left (normalized_add hF.row hG.row V) hs).trans_eq
      (by unfold weightedRows; ring)
  have hi := (hF.integ.add'' hG.integ).const_mul 2
  have hj : Integrable (weightedRows μ R a (F+G)) (law μ N) := by
    refine hi.mono' hu.aestronglyMeasurable ?_
    filter_upwards [ha] with V hV
    rw [Real.norm_of_nonneg hV.1]
    exact hV.2
  refine ⟨hm,fun _ => (hF.row _).add (hG.row _),hj,
    (integral_mono_ae hj hi (ha.mono fun _ h => h.2)).trans ?_⟩
  rw [integral_const_mul,integral_add hF.integ hG.integ]
  exact mul_le_mul_of_nonneg_left (add_le_add hF.bound hG.bound) zero_le_two

end FengWangKac.Sharp.DualFlux
