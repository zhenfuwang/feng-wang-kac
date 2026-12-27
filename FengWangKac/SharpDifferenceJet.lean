import FengWangKac.SharpDifferenceFourth
import FengWangKac.SharpCommonEstimates

/-! # Multiplication of smooth families with scaled moment bounds -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {j k : ℕ} {U V : Sample l L G H c Q → Velocity → ℝ}

structure Jet (j : ℕ) (U : Sample l L G H c Q → Velocity → ℝ) : Prop where
  reg : ∀ x, ContDiff ℝ ∞ (U x)
  val : Sample.family l L G H c Q j (fun y => U y.1 y.2)
  der : ∀ i, Sample.family l L G H c Q (j+1) (fun y => partialD [i] (U y.1) y.2)

theorem Jet.mul (hu : Jet j U) (hv : Jet k V) :
    Jet (j+k) (fun x v => U x v * V x v) := by
  have ha := Sample.calculus l L G H c Q
  refine ⟨fun x => (hu.reg x).mul (hv.reg x),ha.mul hu.val hv.val,fun i => ?_⟩
  have he (x : Sample l L G H c Q) (v : Velocity) :
      partialD [i] (fun z => U x z * V x z) v =
      partialD [i] (U x) v * V x v + U x v * partialD [i] (V x) v :=
    D_mul ((hu.reg x).differentiable (by simp)) ((hv.reg x).differentiable (by simp)) _ _
  simp only [he]
  exact ha.add (ha.weaken (by omega) (ha.mul (hu.der i) hv.val))
    (ha.weaken (by omega) (ha.mul hu.val (hv.der i)))

theorem Jet.power (hu : Jet j U) (hq : 0 < q) :
    Jet (j*q) (fun x v => U x v ^ q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hz : q = 0
    · simpa [hz] using hu
    simp only [Nat.mul_succ,pow_succ]
    exact (ih (by omega)).mul hu

theorem shrink {F : Sample.Points l L G H c Q → ℝ}
    (hF : Sample.family l L G H c Q j F) {a : ℝ} (ha : |a| ≤ 1) :
    Sample.family l L G H c Q j (fun y => a * F y) := by
  intro r hr
  obtain ⟨C,hC,hc⟩ := hF r hr
  refine ⟨C,hC,fun x => ?_⟩
  simp only [mul_left_comm (x.now.h ^ j) a]
  refine (hc x).smaller x.sum_smooth.continuous.measurable (fun v => (x.positive v).le)
    (zero_lt_one.trans hr) (measurable_const.mul (hc x).meas) (fun v => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

theorem root_deriv (hu : ContDiff ℝ ∞ s) (hp : ∀ v, 0 < s v) (q : ℕ)
    (i : Fin 3) (v : Velocity) :
    partialD [i] (root s q) v =
      root s q v * (partialD [i] (logDensity s) v / (4*q)) := by
  have hd : ContDiff ℝ ∞ (logDensity s) := hu.log (fun z => (hp z).ne')
  have ht := (((hd.differentiable (by simp) v).hasFDerivAt).const_mul ((4*(q:ℝ))⁻¹)).exp
  unfold root
  simp only [HigherBernstein.cons,nil,D,div_eq_inv_mul,ht.fderiv,ContinuousLinearMap.smul_apply,
    smul_eq_mul]

end FengWangKac.Sharp.Difference
