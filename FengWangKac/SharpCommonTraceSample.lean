import FengWangKac.SharpCommonTraceMoment
import FengWangKac.SharpCommonTraceRegular

/-! # Moment estimates for the particle marginal and the smoothed reference -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

open HigherBernstein Common
namespace Common

variable {l L G H h p M T c r A B C : ℝ} {n : ℕ} {P : ℝ → Configuration n → ℝ}
variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {v : Velocity} {I : Word}

theorem JetTrace.density_growth (G H : ℝ) (I : Word) (hi : 0 < I.length) :
    ∃ A > (0:ℝ), ∀ {l L : ℝ} (x : JetTrace l L G H) (v : Velocity),
      x.h ^ (I.length-2) * |partialD I (x.f 0) v / x.f 0 v| ≤ exp (A * bracket v) := by
  obtain ⟨A,hA,ha⟩ := Datum.density_growth G H I hi
  refine ⟨A,hA,fun x v => le_of_tendsto
    (((x.jet I v).div (x.value v) (x.pos 0 v).ne').abs.const_mul (x.h ^ (I.length-2))) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨d,hh,he⟩ := x.approx t ht
  simpa only [normalized,hh,he] using ha (d,v)

structure TraceSample (l L G H c M : ℝ) where
  n : ℕ
  count : 1 ≤ n
  start : JetTrace l L G H
  budget : (n:ℝ) * start.h^2 ≤ 1
  now : JetTrace l L G H
  radius : now.h = start.h
  g : Velocity → ℝ
  smooth : ContDiff ℝ ∞ g
  nonneg : ∀ v, 0 ≤ g v
  tail : Tail (fun v => g v + (now.f 0) v) c M
  contraction : ∀ I : Word, ∀ r : ℝ, 1 < r →
    Integrable (fun v => |partialD I g v / (g v + (now.f 0) v)|^r * (g v + (now.f 0) v)) ∧
    (∫ v, |partialD I g v / (g v + (now.f 0) v)|^r * (g v + (now.f 0) v)) ≤
      ∫ V, |joint I (start.product n 0) V / (start.product n 0) V|^r * (start.product n 0) V

namespace TraceSample

def sum (x : TraceSample l L G H c M) (v : Velocity) := x.g v + (x.now.f 0) v

theorem positive (x : TraceSample l L G H c M) (v : Velocity) : 0 < x.sum v :=
  add_pos_of_nonneg_of_pos (x.nonneg v) ((x.now.pos 0) v)

theorem sum_smooth (x : TraceSample l L G H c M) : ContDiff ℝ ∞ x.sum := x.smooth.add (x.now.smooth 0)

theorem particle (hl : 0 < l) (hL : 0 < L) (G H c M : ℝ)
    (I : Word) (hi : 0 < I.length) (hr : 1 < r) :
    ∃ C > (0:ℝ), ∀ x : TraceSample l L G H c M,
      Moment x.sum (fun v => x.now.h^I.length * (partialD I x.g v / x.sum v)) r C := by
  obtain ⟨C,hC,hc⟩ := JetTrace.initial_moment hl hL G H I hi hr
  refine ⟨C,hC,fun x => ?_⟩
  have hb := hc x.start x.count x.budget
  obtain ⟨hu,hv⟩ := x.contraction I r hr
  have hh := x.start.small
  have he (a : ℝ) : |x.now.h ^ I.length * a|^r =
      (x.start.h ^ I.length)^r * |a|^r := by
    rw [x.radius,abs_mul,abs_of_nonneg (by positivity : 0 ≤ x.start.h ^ I.length),
      Real.mul_rpow (by positivity) (abs_nonneg _)]
  refine ⟨measurable_const.mul ((HigherBernstein.smooth x.smooth I).continuous.measurable.div
    x.sum_smooth.continuous.measurable),?_,?_⟩
  · simp only [he,mul_assoc]
    exact hu.const_mul _
  simp_rw [he,mul_assoc,integral_const_mul]
  simp_rw [abs_mul,abs_of_pos (pow_pos hh I.length),Real.mul_rpow
    (pow_pos hh I.length).le (abs_nonneg _),mul_assoc,integral_const_mul] at hb
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans hb

theorem reference (hc : 0 < c) (hM : 0 < M) (l L G H : ℝ)
    (I : Word) (hi : 0 < I.length) (hr : 1 < r) :
    ∃ C > (0:ℝ), ∀ x : TraceSample l L G H c M,
      Moment x.sum (fun v => x.now.h^I.length * (partialD I (x.now.f 0) v / x.sum v)) r C := by
  obtain ⟨A,_,ha⟩ := JetTrace.density_growth G H I hi
  refine ⟨exp (c + (r*A)^2 / (4*c)) * M,by positivity,fun x => ?_⟩
  refine x.tail.test hc x.sum_smooth.continuous.measurable (fun v => (x.positive v).le)
    (zero_lt_one.trans hr) (measurable_const.mul
      ((HigherBernstein.smooth (x.now.smooth 0) I).continuous.measurable.div
      x.sum_smooth.continuous.measurable)) ?_
  intro v
  have hp := x.now.small
  rw [abs_mul,abs_of_pos (pow_pos hp _),abs_div,abs_of_pos (x.positive v)]
  have he := ha x.now v
  change x.now.h ^ (I.length-2) * |partialD I (x.now.f 0) v / (x.now.f 0) v| ≤
    exp (A * bracket v) at he
  rw [abs_div,abs_of_pos ((x.now.pos 0) v)] at he
  exact (mul_le_mul (pow_le_pow_of_le_one hp.le x.now.large (Nat.sub_le I.length 2))
    (div_le_div_of_nonneg_left (abs_nonneg _) ((x.now.pos 0) v)
      (le_add_of_nonneg_left (x.nonneg v)))
    (div_nonneg (abs_nonneg _) (x.positive v).le) (by positivity)).trans he

end TraceSample

end Common

end FengWangKac.Sharp
