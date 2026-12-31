import FengWangKac.BoltzmannHSUzPair

/-! # Integrated cost of the lower order terms in the angular estimate -/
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

def near (f : Velocity → ℝ) (v₀ : Velocity) (δ E : ℝ) :=
  (closedBall v₀ ((1+E)*δ)).indicator f

def overhead (f : Velocity → ℝ) (v₀ : Velocity) (δ r E : ℝ) (p : Pair) :=
  δ^2 * (FisherAt f p.1 * f p.2) + near f v₀ δ E p.1 *
    (FisherAt f p.2 + 1/(δ*r)^2 * f p.2)

theorem near_pos (hf : PositiveDensity f) (v₀ : Velocity) (δ E : ℝ) (v : Velocity) :
    0 ≤ near f v₀ δ E v :=
  indicator_nonneg (fun _ _ => (hf.pos _).le) _

theorem overhead_pos (hf : PositiveDensity f) (v₀ : Velocity) (δ r E : ℝ) (p : Pair) :
    0 ≤ overhead f v₀ δ r E p :=
  add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (fisherAt_pos hf _) (hf.pos _).le))
    (mul_nonneg (near_pos hf _ _ _ _) (add_nonneg (fisherAt_pos hf _)
      (mul_nonneg (by positivity) (hf.pos _).le)))

theorem fisherAt_meas (hf : LogSlice f c C a A L) : Measurable (FisherAt f) := by
  have hs : Measurable (logGradient f) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.measurable.comp (measurable_fderiv _ _)
  exact hf.continuous.measurable.mul (hs.norm.pow_const (2:ℕ))

theorem overhead_meas (hf : LogSlice f c C a A L) (v₀ : Velocity) (δ r E : ℝ) :
    Measurable (overhead f v₀ δ r E) := by
  have h := fisherAt_meas hf
  have hm := hf.continuous.measurable
  have hn : Measurable (near f v₀ δ E) := hm.indicator measurableSet_closedBall
  exact (measurable_const.mul ((h.comp measurable_fst).mul (hm.comp measurable_snd))).add
    ((hn.comp measurable_fst).mul ((h.comp measurable_snd).add
      (measurable_const.mul (hm.comp measurable_snd))))

theorem near_int (hf : PositiveDensity f) (v₀ : Velocity) (δ E : ℝ) :
    Integrable (near f v₀ δ E) := hf.integrable.indicator measurableSet_closedBall

theorem overhead_int (hf : LogSlice f c C a A L) (v₀ : Velocity) (δ r E : ℝ) :
    Integrable (overhead f v₀ δ r E) := by
  have h := fisherAt_int hf
  have hi := hf.density.integrable
  exact ((h.mul_prod hi).const_mul _).add
    ((near_int hf.density v₀ δ E).mul_prod (h.add'' (hi.const_mul _)))

theorem overhead_integral (hf : LogSlice f c C a A L) (v₀ : Velocity) (δ r E : ℝ) :
    (∫ p, overhead f v₀ δ r E p) = δ^2 * information f +
      (∫ v in closedBall v₀ ((1+E)*δ), f v) * (information f + 1/(δ*r)^2) := by
  have h := fisherAt_int hf
  have hi := hf.density.integrable
  have hn := near_int hf.density v₀ δ E
  have hj := hi.const_mul (1/(δ*r)^2)
  unfold overhead
  rw [Measure.volume_eq_prod,integral_add ((h.mul_prod hi).const_mul _)
    (hn.mul_prod (h.add'' hj)),integral_const_mul,integral_prod_mul,
    integral_prod_mul (near f v₀ δ E) (fun w => FisherAt f w + 1/(δ*r)^2 * f w),
    integral_add h hj,integral_const_mul,fisherAt_integral hf,hf.density.mass,mul_one,mul_one]
  unfold near
  rw [integral_indicator measurableSet_closedBall]

theorem rest_bound (hf : PositiveDensity f) (hδ : 0 < δ) (hr : 0 < r)
    (hS : (S.2:ℝ) ∈ Icc r E) (v₀ : Velocity) (e : Direction) :
    rest f S v₀ δ e ≤ overhead f v₀ δ r E (atDirection S e) := by
  let p := atDirection S e
  let V := {e : Direction | (atDirection S e).1 ∈ closedBall v₀ ((1+(S.2:ℝ))*δ)}
  by_cases hv : e ∈ V
  · have hp : p.1 ∈ closedBall v₀ ((1+E)*δ) :=
      closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (add_le_add le_rfl hS.2) hδ.le) hv
    have hk : 1/(δ*(S.2:ℝ))^2 ≤ 1/(δ*r)^2 :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hS.1 hδ.le) 2)
    rw [rest,indicator_of_mem hv]
    change rawRest f S δ e ≤ overhead f v₀ δ r E p
    rw [overhead,near,indicator_of_mem hp]
    have h' := mul_le_mul_of_nonneg_left hk (product_pos hf p).le
    unfold rawRest FisherAt product
    unfold product at h'
    unfold p at h' ⊢
    linarith only [h']
  rw [rest,indicator_of_notMem hv]
  exact overhead_pos hf _ _ _ _ _

end Fisher.LocalCap
end FengWangKac.Boltzmann
