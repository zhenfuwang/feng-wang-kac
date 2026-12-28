import FengWangKac.ItoIncrementSine

/-! # An upper bound on the rate of change of the fourth-power test -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

omit mΩ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E]

theorem young_fourth (hd : 0 < c) (x y : ℝ) :
    6*x*y ≤ (2*c)⁻¹ * x^2 + (18*c) * y^2 := by
  field_simp
  nlinarith only [sq_nonneg (x - 6*c*y)]

theorem fourthRate_le (hr : 0 < r) (hc : 0 < c) (p : Pair Ω E) (w : ℝ × Ω) :
    fourthRate p r w ≤ (2*c)⁻¹ * sineFourth r (p.2 w.1 w.2) +
      (18*c) * (‖p.1 w‖^4) := by
  rw [show ‖p.1 w‖^4 = energy p.1 w ^ 2 by rw [energy,← pow_mul]]
  refine le_trans ?_ (young_fourth hc (sineSq r (p.2 w.1 w.2)) (energy p.1 w))
  rw [fourthRate,cosineRate,cosineRate,← sub_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cosine_difference hr _) (sq_nonneg _)

end FengWangKac.Ito
