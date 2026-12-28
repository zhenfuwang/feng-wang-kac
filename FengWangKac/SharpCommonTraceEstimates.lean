import FengWangKac.SharpCommonTraceSample

/-! # Logarithmic derivatives of the sum density at a weak trace -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

open HigherBernstein Common
namespace Common

variable {l L G H h p M T c r A B C : ℝ} {n : ℕ} {P : ℝ → Configuration n → ℝ}
variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {v : Velocity} {I : Word}

open Higher Bernstein

namespace TraceSample

abbrev Points (l L G H c M : ℝ) := Σ _ : TraceSample l L G H c M, Velocity

def family (l L G H c M : ℝ) :=
  Uniform (Y := fun _ => Velocity) (fun x : TraceSample l L G H c M => x.now.h) (fun x => x.sum)

theorem calculus (l L G H c M : ℝ) : Calculus (family l L G H c M) :=
  uniform_calculus (fun x => x.now.small) (fun x => x.now.large)
    (fun x => x.sum_smooth.continuous.measurable) (fun x v => (x.positive v).le)

theorem density (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c) (hM : 0 < M)
    (I : Word) (hi : 0 < I.length) :
    family l L G H c M I.length (normalized (fun y => y.1.sum) (fun y => y.2) I) := by
  intro r hr
  obtain ⟨A,hA,ha⟩ := particle hl hL G H c M I hi hr
  obtain ⟨B,hB,hb⟩ := reference hc hM l L G H I hi hr
  refine ⟨2^r * (A+B),by positivity,fun x => ?_⟩
  have he (v : Velocity) : x.now.h ^ I.length *
      normalized (fun y : Points l L G H c M => y.1.sum) (fun y => y.2) I ⟨x,v⟩ =
      x.now.h^I.length * (partialD I x.g v / x.sum v) +
      x.now.h^I.length * (partialD I (x.now.f 0) v / x.sum v) := by
    change x.now.h ^ I.length * (partialD I x.sum v / x.sum v) = _
    unfold sum
    rw [partial_addition x.smooth (x.now.smooth 0),add_div,mul_add]
  simp only [he]
  exact (ha x).combine (hb x) x.sum_smooth.continuous.measurable
    (fun v => (x.positive v).le) (zero_lt_one.trans hr) ((ha x).meas.add (hb x).meas)
    (fun _ => abs_add_le _ _)

theorem logarithm (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c) (hM : 0 < M)
    (I : Word) (hi : 0 < I.length) :
    family l L G H c M I.length (fun y => partialD I (logDensity y.1.sum) y.2) :=
  (calculus l L G H c M).to_log 0 (f := fun y : Points l L G H c M => y.1.sum) (z := fun y : Points l L G H c M => y.2)
    (fun y => y.1.positive) (fun y => y.1.sum_smooth) (density hl hL G H hc hM) I hi

theorem ref_logarithm (hc : 0 < c) (hM : 0 < M) (l L G H : ℝ)
    (I : Word) (hi : 0 < I.length) :
    family l L G H c M I.length (fun y => partialD I (logDensity (y.1.now.f 0)) y.2) := by
  intro r hr
  obtain ⟨A,_,ha⟩ := JetTrace.log_growth G H I hi
  refine ⟨exp (c + (r*A)^2 / (4*c)) * M,by positivity,fun x => ?_⟩
  have hd : ContDiff ℝ ∞ (logDensity (x.now.f 0)) :=
    (x.now.smooth 0).log fun v => ((x.now.pos 0) v).ne'
  refine x.tail.test hc x.sum_smooth.continuous.measurable (fun v => (x.positive v).le)
    (zero_lt_one.trans hr)
    (measurable_const.mul (HigherBernstein.smooth hd I).continuous.measurable) ?_
  intro v
  rw [abs_mul,abs_of_nonneg (pow_nonneg x.now.small.le _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one x.now.small.le x.now.large
    (Nat.sub_le I.length 2)) (abs_nonneg _)).trans (ha x.now v)

theorem relative_score (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c) (hM : 0 < M)
    (I : Word) (i : Fin 3) : family l L G H c M (I.length + 1)
      (fun y => partialD I (fun v => (logGradient y.1.sum v - logGradient (y.1.now.f 0) v) i) y.2) := by
  have he (y : Points l L G H c M) :
      partialD I (fun v => (logGradient y.1.sum v - logGradient (y.1.now.f 0) v) i) y.2 =
      partialD (I ++ [i]) (logDensity y.1.sum) y.2 -
      partialD (I ++ [i]) (logDensity (y.1.now.f 0)) y.2 := by
    have hu : ContDiff ℝ ∞ (logDensity y.1.sum) := y.1.sum_smooth.log fun v => (y.1.positive v).ne'
    have hv : ContDiff ℝ ∞ (logDensity (y.1.now.f 0)) :=
      (y.1.now.smooth 0).log fun v => ((y.1.now.pos 0) v).ne'
    simp only [PiLp.sub_apply,score_coordinate,Ordered.derivative_append]
    rw [partial_subtraction (HigherBernstein.smooth hu [i]) (HigherBernstein.smooth hv [i])]
  simp only [he]
  have hi : 0 < (I ++ [i]).length := by simp
  simpa only [List.length_append,List.length_singleton] using
    (calculus l L G H c M).sub (logarithm hl hL G H hc hM _ hi) (ref_logarithm hc hM l L G H _ hi)

end TraceSample

theorem trace_moments (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c) (hM : 0 < M)
    (I : Word) (hi : 0 < I.length) (hr : 1 ≤ r) :
    ∃ C > (0:ℝ), ∀ x : TraceSample l L G H c M, LogMoments x.sum (x.now.f 0) x.now.h I r C := by
  have ht : 1 < r+1 := by linarith
  obtain ⟨A,hA,ha⟩ := TraceSample.logarithm hl hL G H hc hM I hi _ ht
  obtain ⟨B,hB,hb⟩ := TraceSample.ref_logarithm hc hM l L G H I hi _ ht
  refine ⟨A+B+M,by positivity,fun x => ?_⟩
  have hs := fun v => (x.positive v).le
  have hm := x.sum_smooth.continuous.measurable
  have hu := ((ha x).reduce hr hc hs hm x.tail).enlarge (show A+M ≤ A+B+M by linarith)
  have hv := ((hb x).reduce hr hc hs hm x.tail).enlarge (show B+M ≤ A+B+M by linarith)
  refine ⟨hu,hv,?_⟩
  have hr₀ := zero_lt_one.trans_le hr
  rw [two_mul,add_div]
  exact add_le_add (hu.unscale x.now.small hr₀ hs).2 (hv.unscale x.now.small hr₀ hs).2

end Common

end FengWangKac.Sharp
