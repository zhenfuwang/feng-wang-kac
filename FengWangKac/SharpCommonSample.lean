import FengWangKac.SharpCommonTrial
import FengWangKac.SharpCommonRegular
import FengWangKac.SharpCommonWeight

/-!
# Derivative costs at the sum density

A sample records a smoothed particle trajectory at one time. The
initial and final reference use the same radius. The sum density
dominates the two terms separately.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open HigherBernstein

structure Sample (l L G H c M : ℝ) where
  start : Trial l L G H
  now : Datum G H
  radius : now.h = start.d.h
  g : Velocity → ℝ
  smooth : ContDiff ℝ ∞ g
  nonneg : ∀ v, 0 ≤ g v
  tail : Tail (fun v => g v + now.ref v) c M
  contraction : ∀ I : Word, ∀ r : ℝ, 1 < r →
    Integrable (fun v => |partialD I g v / (g v + now.ref v)|^r * (g v + now.ref v)) ∧
    (∫ v, |partialD I g v / (g v + now.ref v)|^r * (g v + now.ref v)) ≤
      ∫ V, |joint I start.density V / start.density V|^r * start.density V

namespace Sample
variable {l L G H c M r : ℝ}

def sum (x : Sample l L G H c M) (v : Velocity) := x.g v + x.now.ref v

theorem positive (x : Sample l L G H c M) (v : Velocity) : 0 < x.sum v :=
  add_pos_of_nonneg_of_pos (x.nonneg v) (x.now.positive v)

theorem sum_smooth (x : Sample l L G H c M) : ContDiff ℝ ∞ x.sum := x.smooth.add x.now.smooth

theorem particle (hl : 0 < l) (hL : 0 < L) (G H c M : ℝ)
    (I : Word) (hi : 0 < I.length) (hr : 1 < r) :
    ∃ C > (0:ℝ), ∀ x : Sample l L G H c M,
      Moment x.sum (fun v => x.now.h^I.length * (partialD I x.g v / x.sum v)) r C := by
  obtain ⟨C,hC,hc⟩ := Trial.initial_moment hl hL G H I hi hr
  refine ⟨C,hC,fun x => ?_⟩
  have hb := (hc x.start).bound
  obtain ⟨hu,hv⟩ := x.contraction I r hr
  have hh := x.start.d.small
  have he (a : ℝ) : |x.now.h ^ I.length * a|^r =
      (x.start.d.h ^ I.length)^r * |a|^r := by
    rw [x.radius,abs_mul,abs_of_nonneg (by positivity : 0 ≤ x.start.d.h ^ I.length),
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
    ∃ C > (0:ℝ), ∀ x : Sample l L G H c M,
      Moment x.sum (fun v => x.now.h^I.length * (partialD I x.now.ref v / x.sum v)) r C := by
  obtain ⟨A,_,ha⟩ := Datum.density_growth G H I hi
  refine ⟨exp (c + (r*A)^2 / (4*c)) * M,by positivity,fun x => ?_⟩
  refine x.tail.test hc x.sum_smooth.continuous.measurable (fun v => (x.positive v).le)
    (zero_lt_one.trans hr) (measurable_const.mul
      ((HigherBernstein.smooth x.now.smooth I).continuous.measurable.div
      x.sum_smooth.continuous.measurable)) ?_
  intro v
  have hp := x.now.small
  rw [abs_mul,abs_of_pos (pow_pos hp _),abs_div,abs_of_pos (x.positive v)]
  have he := ha (x.now,v)
  change x.now.h ^ (I.length-2) * |partialD I x.now.ref v / x.now.ref v| ≤
    exp (A * bracket v) at he
  rw [abs_div,abs_of_pos (x.now.positive v)] at he
  exact (mul_le_mul (pow_le_pow_of_le_one hp.le x.now.large (Nat.sub_le I.length 2))
    (div_le_div_of_nonneg_left (abs_nonneg _) (x.now.positive v)
      (le_add_of_nonneg_left (x.nonneg v)))
    (div_nonneg (abs_nonneg _) (x.positive v).le) (by positivity)).trans he

end Sample
end FengWangKac.Sharp.Common
