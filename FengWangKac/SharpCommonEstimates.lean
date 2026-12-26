import FengWangKac.SharpCommonSample

/-! # Uniform logarithmic moment estimates and the relative score -/

noncomputable section
open Real MeasureTheory
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open Higher HigherBernstein Bernstein

theorem partial_addition {f g : Velocity → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (I : Word) : partialD I (fun v => f v + g v) = fun v => partialD I f v + partialD I g v := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext v
    rw [cons,ih,D_add ((HigherBernstein.smooth hf I).differentiable (by simp))
      ((HigherBernstein.smooth hg I).differentiable (by simp)),cons,cons]

theorem partial_subtraction {f g : Velocity → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (I : Word) : partialD I (fun v => f v - g v) = fun v => partialD I f v - partialD I g v := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    funext v
    rw [cons,ih,cons,cons,D,fderiv_fun_sub ((HigherBernstein.smooth hf I).differentiable
      (by simp) v) ((HigherBernstein.smooth hg I).differentiable (by simp) v)]
    rfl

theorem score_coordinate (f : Velocity → ℝ) (i : Fin 3) (v : Velocity) :
    logGradient f v i = partialD [i] (logDensity f) v := by
  rw [cons,nil,← gradient_inner]
  simp [logGradient,basis,EuclideanSpace.inner_single_right]

namespace Sample
variable {l L G H c M : ℝ}

abbrev Points (l L G H c M : ℝ) := Σ _ : Sample l L G H c M, Velocity

def family (l L G H c M : ℝ) :=
  Uniform (Y := fun _ => Velocity) (fun x : Sample l L G H c M => x.now.h) (fun x => x.sum)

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
      x.now.h^I.length * (partialD I x.now.ref v / x.sum v) := by
    change x.now.h ^ I.length * (partialD I x.sum v / x.sum v) = _
    unfold sum
    rw [partial_addition x.smooth x.now.smooth,add_div,mul_add]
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
    family l L G H c M I.length (fun y => partialD I (logDensity y.1.now.ref) y.2) := by
  intro r hr
  obtain ⟨C,hC,ha⟩ := Tail.reference hc hM G H I hi hr
  exact ⟨C,hC,fun x => ha x.now x.sum x.tail x.sum_smooth.continuous.measurable
    (fun v => (x.positive v).le)⟩

theorem relative_score (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c) (hM : 0 < M)
    (I : Word) (i : Fin 3) : family l L G H c M (I.length + 1)
      (fun y => partialD I (fun v => (logGradient y.1.sum v - logGradient y.1.now.ref v) i) y.2) := by
  have he (y : Points l L G H c M) :
      partialD I (fun v => (logGradient y.1.sum v - logGradient y.1.now.ref v) i) y.2 =
      partialD (I ++ [i]) (logDensity y.1.sum) y.2 -
      partialD (I ++ [i]) (logDensity y.1.now.ref) y.2 := by
    have hu : ContDiff ℝ ∞ (logDensity y.1.sum) := y.1.sum_smooth.log fun v => (y.1.positive v).ne'
    have hv : ContDiff ℝ ∞ (logDensity y.1.now.ref) :=
      y.1.now.smooth.log fun v => (y.1.now.positive v).ne'
    simp only [PiLp.sub_apply,score_coordinate,Ordered.derivative_append]
    rw [partial_subtraction (HigherBernstein.smooth hu [i]) (HigherBernstein.smooth hv [i])]
  simp only [he]
  have hi : 0 < (I ++ [i]).length := by simp
  simpa only [List.length_append,List.length_singleton] using
    (calculus l L G H c M).sub (logarithm hl hL G H hc hM _ hi) (ref_logarithm hc hM l L G H _ hi)

end Sample
end FengWangKac.Sharp.Common
