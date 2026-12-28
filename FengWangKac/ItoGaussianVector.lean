import FengWangKac.ItoJointPhase
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Characteristic function of the independent Gaussian increment law -/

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

abbrev normalVector (ι : Type*) [Fintype ι] (r : ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 r.toNNReal)

theorem gaussian_characteristic (hr : 0 ≤ r) (a : EuclideanSpace ℝ ι) :
    charFun ((normalVector ι r).map (WithLp.toLp 2)) a =
      Complex.exp ((r:ℂ) * (-((∑ i, (a i)^2 : ℝ) : ℂ) / 2)) := by
  rw [normalVector,charFun_pi]
  simp_rw [charFun_gaussianReal,Real.coe_toNNReal _ hr,Complex.ofReal_zero,
    mul_zero,zero_mul,zero_sub]
  rw [← Complex.exp_sum,Complex.ofReal_sum,← Finset.sum_neg_distrib,
    Finset.sum_div,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem vector_map_phase (Q : Measure Ω) {X : Ω → ι → ℝ} (hx : Measurable X)
    (a : EuclideanSpace ℝ ι) :
    charFun ((Q.map X).map (WithLp.toLp 2)) a =
      ∫ x, phase (∑ i, a i * X x i) ∂Q := by
  rw [charFun_apply,← MeasurableEquiv.coe_toLp,integral_map_equiv]
  rw [integral_map hx.aemeasurable]
  · simp only [MeasurableEquiv.coe_toLp,PiLp.inner_apply,PiLp.toLp_apply,RCLike.inner_apply,
      starRingEnd_apply,star_trivial,phase]
  exact (show Continuous (fun y : ι → ℝ =>
    Complex.exp (↑⟪WithLp.toLp 2 y,a⟫_ℝ * Complex.I)) by fun_prop).aestronglyMeasurable

end FengWangKac.Ito
