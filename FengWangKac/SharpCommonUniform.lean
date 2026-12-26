import FengWangKac.SharpCommonMoment

/-! # A uniform moment calculus allowing a varying particle count -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.Common

variable {X : Type} {Y : X → Type} [∀ x, MeasureSpace (Y x)]

def Uniform (h : X → ℝ) (W : ∀ x, Y x → ℝ) (j : ℕ) (u : (Σ x, Y x) → ℝ) : Prop :=
  ∀ r : ℝ, 1 < r → ∃ C > (0:ℝ), ∀ x, Moment (W x) (fun v => h x ^ j * u ⟨x,v⟩) r C

variable {h : X → ℝ} {W : ∀ x, Y x → ℝ}

theorem uniform_calculus (hh : ∀ x, 0 < h x) (hh' : ∀ x, h x ≤ 1)
    (hm : ∀ x, Measurable (W x)) (hw : ∀ x v, 0 ≤ W x v) :
    Calculus (Uniform h W) := by
  constructor
  · intro j r hr
    refine ⟨1,zero_lt_one,fun x => ⟨by fun_prop,?_,?_⟩⟩ <;>
      simp [Real.zero_rpow (zero_lt_one.trans hr).ne']
  · intro j u v hu hv r hr
    obtain ⟨A,hA,ha⟩ := hu r hr
    obtain ⟨B,hB,hb⟩ := hv r hr
    refine ⟨2^r * (A+B),by positivity,fun x => ?_⟩
    simp only [mul_add (h x ^ j)]
    exact (ha x).combine (hb x) (hm x) (hw x) (zero_lt_one.trans hr)
      ((ha x).meas.add (hb x).meas) (fun _ => abs_add_le _ _)
  · intro j u v hu hv r hr
    obtain ⟨A,hA,ha⟩ := hu r hr
    obtain ⟨B,hB,hb⟩ := hv r hr
    refine ⟨2^r * (A+B),by positivity,fun x => ?_⟩
    simp only [mul_sub]
    exact (ha x).combine (hb x) (hm x) (hw x) (zero_lt_one.trans hr)
      ((ha x).meas.sub (hb x).meas) (fun _ => abs_sub _ _)
  · intro j k u v hu hv r hr
    obtain ⟨A,hA,ha⟩ := hu (r*2) (by linarith)
    obtain ⟨B,hB,hb⟩ := hv (r*2) (by linarith)
    refine ⟨A+B,by positivity,fun x => ?_⟩
    simp only [pow_add,mul_mul_mul_comm (h x ^ j) (h x ^ k)]
    exact (ha x).product (hb x) (hm x) (hw x)
  intro j k u hj hu r hr
  obtain ⟨A,hA,ha⟩ := hu r hr
  refine ⟨A,hA,fun x => ?_⟩
  have he : (fun v => h x ^ k * u ⟨x,v⟩) =
      fun v => h x ^ (k-j) * (h x ^ j * u ⟨x,v⟩) := by
    funext v
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hj]
  rw [he]
  refine (ha x).smaller (hm x) (hw x) (zero_lt_one.trans hr)
    (measurable_const.mul (ha x).meas) fun v => ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg (hh x).le _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hh x).le (hh' x))

end FengWangKac.Sharp.Common
