import FengWangKac.BernsteinQuotient

/-!
# The weighted product estimate of Section 2.3

For any finite sum of squares, the mixed term in the product rule can
be paid for with half of the quadratic dissipation. The weight needs to
be positive only at the point of evaluation.
-/

noncomputable section
open Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac
namespace Higher

variable {v : Velocity} {a : ℝ}

private theorem mixed_square (S : DiffusionFrame) (q : Velocity)
    (ha : 0 < a) {g : Velocity → ℝ} (hg : DifferentiableAt ℝ g v) :
    -2 * frameBilinear S q (gradient (fun x => g x ^ 2) v) ≤
      a / 2 * frameQuadratic S (gradient g v) + 8 * (frameQuadratic S q / a) * g v ^ 2 := by
  have he : frameBilinear S q (gradient (fun x => g x ^ 2) v) =
      2 * (g v * frameBilinear S q (gradient g v)) := by
    simp only [sq, frameBilinear_gradient_mul hg hg, two_mul]
  rw [he]
  simp only [frameBilinear, frameQuadratic, sum_div, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  field_simp
  nlinarith only [sq_nonneg (a * ⟪gradient g v,S k⟫_ℝ + 4 * g v * ⟪q,S k⟫_ℝ)]

theorem mixed_squares {ι : Type*} [Fintype ι] (S : DiffusionFrame) (q : Velocity)
    (ha : 0 < a) {g : ι → Velocity → ℝ} (hg : ∀ i, DifferentiableAt ℝ (g i) v) :
    -2 * frameBilinear S q (gradient (fun x => ∑ i, g i x ^ 2) v) ≤
      a / 2 * (∑ i, frameQuadratic S (gradient (g i) v)) +
      8 * (frameQuadratic S q / a) * (∑ i, g i v ^ 2) := by
  have he : frameBilinear S q (gradient (fun x => ∑ i, g i x ^ 2) v) =
      ∑ i, frameBilinear S q (gradient (fun x => g i x ^ 2) v) := by
    unfold frameBilinear gradient
    rw [fderiv_fun_sum (A := fun i x => g i x ^ 2) (fun i _ => (hg i).pow 2)]
    simp only [map_sum, sum_inner, mul_sum]
    exact sum_comm
  simp only [he, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => mixed_square S q ha (hg i)

end Higher

/-- A common weighted inequality for the score square and the normalized
Hessian square. The scalar E is the sum of the component dissipations. -/
theorem scoreOperator_weighted {ι : Type*} [Fintype ι]
    {S : DiffusionFrame} {p : Velocity} {φ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
    {t : ℝ} {v : Velocity} {E B : ℝ}
    (hφ : ContDiff ℝ (1 + 1) φ) (hw : 0 < φ v)
    (hs : ContDiff ℝ (1 + 1) (u t)) (hd : DifferentiableAt ℝ (fun s => u s v) t)
    (g : ι → Velocity → ℝ) (hg : ∀ i, DifferentiableAt ℝ (g i) v)
    (hu : u t = fun x => ∑ i, g i x ^ 2)
    (he : E = ∑ i, frameQuadratic S (gradient (g i) v))
    (hb : scoreOperator S p u t v ≤ -E + B) :
    scoreOperator S p (fun s x => φ x * u s x) t v ≤
      φ v * (-E / 2 + B) +
        (|frameLaplacian S φ v + 2 * frameBilinear S p (gradient φ v)| +
          8 * (frameQuadratic S (gradient φ v) / φ v)) * u t v := by
  have hn : 0 ≤ u t v := by rw [hu]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hm := Higher.mixed_squares S (gradient φ v) hw hg
  have huv := congrFun hu v
  rw [← hu, ← he, ← huv] at hm
  have ha := mul_le_mul_of_nonneg_left hb hw.le
  have hq := mul_le_mul_of_nonneg_left
    (neg_le_abs (frameLaplacian S φ v + 2 * frameBilinear S p (gradient φ v))) hn
  rw [scoreOperator_mul (f := fun _ => φ) (g := u) hφ hs (differentiableAt_const _) hd]
  have hz : scoreOperator S p (fun _ => φ) t v =
      -(frameLaplacian S φ v + 2 * frameBilinear S p (gradient φ v)) := by
    rw [scoreOperator, deriv_const]
    ring
  rw [hz]
  linarith only [ha, hm, hq]

end FengWangKac
