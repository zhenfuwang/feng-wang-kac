import FengWangKac.ItoJointGaussian

/-! # Fourth-moment scaling of the centered Gaussian law -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}
variable {ι : Type*} [Fintype ι] {U : ι → ℝ × Ω → E} {W : ι → ℝ → Ω → ℝ}
  {H : Ω → ℂ}
open ProbabilityTheory
open scoped NNReal

theorem fourth_integrable (v : ℝ≥0) :
    Integrable (fun x : ℝ => x^4) (gaussianReal 0 v) := by
  have hi : MemLp (id : ℝ → ℝ) (↑(4 : ℕ)) (gaussianReal 0 v) :=
    memLp_id_gaussianReal' _ (by simp)
  simpa only [id_eq,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using
    hi.integrable_norm_pow (by decide)

def fourthConstant : ℝ := ∫ x : ℝ, x^4 ∂gaussianReal 0 1

theorem fourthConstant_nonneg : 0 ≤ fourthConstant :=
  integral_nonneg fun _ => by positivity

theorem fourth_scaling (hr : 0 ≤ r) :
    (∫ x : ℝ, x^4 ∂gaussianReal 0 r.toNNReal) = r^2 * fourthConstant := by
  have hm : (gaussianReal 0 1).map (fun x => Real.sqrt r * x) = gaussianReal 0 r.toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact Subtype.ext ((Real.sq_sqrt hr).trans (Real.coe_toNNReal _ hr).symm)
  rw [← hm,integral_map (by fun_prop : Measurable (fun x : ℝ => Real.sqrt r * x)).aemeasurable
    (show Measurable (fun x : ℝ => x^4) by fun_prop).aestronglyMeasurable]
  have he : Real.sqrt r ^ 4 = r^2 := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt hr]
  simp only [mul_pow,he,integral_const_mul,fourthConstant]

end FengWangKac.Ito
