import FengWangKac.SharpFirstGradient
import FengWangKac.SharpCommonMoment

/-! # A fourth moment for the logarithmic test from a likelihood power -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.First

variable {p M : ℝ} {g f : Velocity → ℝ}

def logFourth (p M : ℝ) := 2 * log 2 ^ 4 + 2 * (((p-1)/4)⁻¹)^4 * M

theorem scalar_fourth (hp : 1 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    |slope x y|^4 * (x+y) ≤ 2 * log 2 ^ 4 * y +
      2 * (((p-1)/4)⁻¹)^4 * (y * (x/y)^p) := by
  let a := (p-1)/4
  have ha : 0 < a := by unfold a; linarith
  have h₀ : 0 < (x+y)/(2*y) := by positivity
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  rcases le_total x y with h | h
  · have hu : |slope x y| ≤ log 2 := by
      rw [slope,abs_le]
      constructor
      · rw [← log_inv]
        exact log_le_log (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith)
      · exact (log_nonpos h₀.le ((div_le_one (by positivity)).mpr (by linarith))).trans hl
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu 4) (by linarith : x+y ≤ 2*y)
      (by positivity) (by positivity)).trans_eq (by ring)
  · have h₁ : 1 ≤ (x+y)/(2*y) := (one_le_div (by positivity)).mpr (by linarith)
    have hu : |slope x y| ≤ a⁻¹ * (x/y)^a := by
      rw [slope,abs_of_nonneg (Real.log_nonneg h₁),← div_eq_inv_mul]
      refine (log_le_log h₀ ?_).trans (log_le_rpow_div (div_nonneg hx hy.le) ha)
      rw [div_le_div_iff₀ (by positivity) hy]
      nlinarith only [mul_le_mul_of_nonneg_right h hy.le]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu 4)
      (by linarith : x+y ≤ 2*x) (by positivity) (by positivity)).trans_eq ?_
    have hr : (x/y)^p = ((x/y)^a)^4 * (x/y) := by
      have hz : 0 < x/y := div_pos (hy.trans_le h) hy
      rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_add_one hz.ne']
      congr 1
      unfold a
      norm_num
    rw [hr,mul_pow]
    change _ = 2 * (a⁻¹)^4 * _
    field_simp

def Fourth (s x : Velocity → ℝ) (C : ℝ) : Prop :=
  Integrable (fun v => x v ^ 4 * s v) ∧ (∫ v, x v ^ 4 * s v) ≤ C

theorem psi_fourth (hp : 1 < p) (hg : ∀ v, 0 ≤ g v) (hf : PositiveDensity f)
    (hc : Continuous (psi g f)) (hm : Continuous (g+f))
    (hi : Integrable (fun v => f v * (g v / f v)^p))
    (hb : (∫ v, f v * (g v / f v)^p) ≤ M) :
    Fourth (g + f) (psi g f) (logFourth p M) := by
  let A := 2 * log 2 ^ 4
  let B := 2 * (((p-1)/4)⁻¹)^4
  let X (v : Velocity) := A * f v + B * (f v * (g v / f v)^p)
  have hX : Integrable X := (hf.integrable.const_mul A).add (hi.const_mul B)
  have hu (v) : psi g f v ^ 4 * (g+f) v ≤ X v := by
    have h := scalar_fourth hp (hg v) (hf.pos v)
    rw [Even.pow_abs (by decide : Even 4)] at h
    exact h
  have hd : Integrable (fun v => psi g f v ^ 4 * (g+f) v) := by
    refine hX.mono' ((hc.pow 4).mul hm).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (show 0 ≤ (g+f) v from add_nonneg (hg v) (hf.pos v).le))]
    exact hu v
  refine ⟨hd,(integral_mono hd hX hu).trans ?_⟩
  unfold X
  rw [integral_add (hf.integrable.const_mul A) (hi.const_mul B),integral_const_mul,
    integral_const_mul,hf.mass,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (show 0 ≤ B by unfold B; positivity))

end FengWangKac.Sharp.First
