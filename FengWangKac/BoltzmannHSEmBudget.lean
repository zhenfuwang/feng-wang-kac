import FengWangKac.BoltzmannHSEmAngular
import FengWangKac.BoltzmannHSUzLocal
import FengWangKac.BoltzmannHSEyMass

/-! # The integrated remainder for the two-radius angular estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Two

def remainder (f : Velocity → ℝ) (v₀ : Velocity) (δ r E : ℝ) (p : Pair) :=
  δ^2 * (FisherAt f p.1 * f p.2) + near f v₀ δ E p.1 * FisherAt f p.2 +
    1/(δ^3*r^2) * ((closedBall v₀ (δ^2)).indicator f p.1 * f p.2) +
    δ^4/r^2 * (f p.1 * f p.2)

theorem remainder_pos (hf : PositiveDensity f) (v₀ : Velocity) (hd : 0 < δ) (r E : ℝ)
    (p : Pair) : 0 ≤ remainder f v₀ δ r E p := by
  have h₁ := fisherAt_pos hf p.1
  have h₂ := fisherAt_pos hf p.2
  have h₃ := near_pos hf v₀ δ E p.1
  have h₄ : 0 ≤ (closedBall v₀ (δ^2)).indicator f p.1 :=
    indicator_nonneg (fun _ _ => (hf.pos _).le) _
  have h₅ := hf.pos p.1
  have h₆ := hf.pos p.2
  unfold remainder
  positivity

theorem remainder_meas (hf : LogSlice f c C a A L) (v₀ : Velocity) (δ r E : ℝ) :
    Measurable (remainder f v₀ δ r E) := by
  have h := fisherAt_meas hf
  have hm := hf.continuous.measurable
  have hn : Measurable (near f v₀ δ E) := hm.indicator measurableSet_closedBall
  have hs : Measurable ((closedBall v₀ (δ^2)).indicator f) := hm.indicator measurableSet_closedBall
  unfold remainder
  fun_prop

theorem remainder_int (hf : LogSlice f c C a A L) (v₀ : Velocity) (δ r E : ℝ) :
    Integrable (remainder f v₀ δ r E) := by
  have h := fisherAt_int hf
  have hi := hf.density.integrable
  have hs : Integrable ((closedBall v₀ (δ^2)).indicator f) := hi.indicator measurableSet_closedBall
  exact ((((h.mul_prod hi).const_mul _).add ((near_int hf.density v₀ δ E).mul_prod h)).add
    ((hs.mul_prod hi).const_mul _)).add ((hi.mul_prod hi).const_mul _)

theorem remainder_integral (hf : LogSlice f c C a A L) (v₀ : Velocity) (δ r E : ℝ) :
    (∫ p, remainder f v₀ δ r E p) = δ^2 * information f +
      (∫ v in closedBall v₀ ((1+E)*δ), f v) * information f +
      1/(δ^3*r^2) * (∫ v in closedBall v₀ (δ^2), f v) + δ^4/r^2 := by
  have h := fisherAt_int hf
  have hi := hf.density.integrable
  have hn := near_int hf.density v₀ δ E
  have hs : Integrable ((closedBall v₀ (δ^2)).indicator f) := hi.indicator measurableSet_closedBall
  have h₁ := (h.mul_prod hi).const_mul (δ^2)
  have h₂ := hn.mul_prod h
  have h₃ := (hs.mul_prod hi).const_mul (1/(δ^3*r^2))
  have h₄ := (hi.mul_prod hi).const_mul (δ^4/r^2)
  unfold remainder
  rw [Measure.volume_eq_prod,integral_add ((h₁.add'' h₂).add'' h₃) h₄,
    integral_add (h₁.add'' h₂) h₃, integral_add h₁ h₂]
  simp only [integral_const_mul,integral_prod_mul,fisherAt_integral hf,hf.density.mass,
    near,integral_indicator measurableSet_closedBall,mul_one]

theorem rest_bound (hf : PositiveDensity f) (hd : 0 < δ) (hr : 0 < r)
    (hS : (S.2:ℝ) ∈ Icc r E) (v₀ : Velocity) (e : Direction) :
    twoRest f S v₀ δ e ≤ remainder f v₀ δ r E (atDirection S e) := by
  let p := atDirection S e
  have h₁ : twoWide f S v₀ δ e ≤
      δ^2 * (FisherAt f p.1 * f p.2) + near f v₀ δ E p.1 * FisherAt f p.2 := by
    by_cases hv : e ∈ {e : Direction | (atDirection S e).1 ∈
        closedBall v₀ ((1+(S.2:ℝ))*δ)}
    · have hp : p.1 ∈ closedBall v₀ ((1+E)*δ) :=
        closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (add_le_add le_rfl hS.2) hd.le) hv
      rw [twoWide,indicator_of_mem hv,near,indicator_of_mem hp]
      unfold FisherAt twoRaw p product
      exact le_of_eq (by ring)
    rw [twoWide,indicator_of_notMem hv]
    have := near_pos hf v₀ δ E p.1
    have := fisherAt_pos hf p.1
    have := fisherAt_pos hf p.2
    have := hf.pos p.2
    positivity
  have hh := pow_le_pow_left₀ hr.le hS.1 2
  have h₂ : twoSmall f S v₀ δ e ≤
      1/(δ^3*r^2) * ((closedBall v₀ (δ^2)).indicator f p.1 * f p.2) := by
    have he : twoSmall f S v₀ δ e =
        1/(δ^3*(S.2:ℝ)^2) * ((closedBall v₀ (δ^2)).indicator f p.1 * f p.2) := by
      by_cases hx : p.1 ∈ closedBall v₀ (δ^2)
      · rw [twoSmall,indicator_of_mem (show e ∈ {e : Direction | (atDirection S e).1 ∈
          closedBall v₀ (δ^2)} from hx),indicator_of_mem hx]
        exact mul_comm _ _
      rw [twoSmall,indicator_of_notMem (show e ∉ {e : Direction | (atDirection S e).1 ∈
        closedBall v₀ (δ^2)} from hx),indicator_of_notMem hx,zero_mul,mul_zero]
    rw [he]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hh (by positivity))) (mul_nonneg
        (indicator_nonneg (fun _ _ => (hf.pos _).le) _) (hf.pos _).le)
  refine add_le_add (add_le_add h₁ h₂) ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hh) (product_pos hf _).le

end Two
end Fisher.LocalCap
end FengWangKac.Boltzmann
