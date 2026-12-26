import FengWangKac.GroundStateDrift
import FengWangKac.GaussianPoincare

/-!
# Gaussian Poincaré with a mass deficit

After a cutoff the transformed function is nonnegative and its second
moment is at most one. The deficit is paid only once, without any
normalization by the remaining mass.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.TruncatedGroundState
open GroundState

variable {g : Velocity → ℝ}

private theorem first_integrable (hc : Continuous g) (hp : ∀ v, 0 ≤ g v)
    (hi : Integrable (fun v => g v ^ 2 * maxwellian v)) :
    Integrable (fun v => g v * maxwellian v) := by
  refine (hi.add'' maxwellian_integrable).mono'
    (hc.mul maxwellian_smooth.continuous).aestronglyMeasurable ?_
  filter_upwards with v
  have hm := (maxwellian_pos v).le
  rw [Real.norm_of_nonneg (mul_nonneg (hp v) hm)]
  have h : g v ≤ g v ^ 2 + 1 := by nlinarith only [sq_nonneg (g v - 1), sq_nonneg (g v)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h hm

private theorem centered (hi : Integrable (fun v => g v ^ 2 * maxwellian v))
    (hj : Integrable (fun v => g v * maxwellian v)) (a : ℝ) :
    Integrable (fun v => (g v - a) ^ 2 * maxwellian v) ∧
    (∫ v, (g v - a) ^ 2 * maxwellian v) = (∫ v, g v ^ 2 * maxwellian v) -
      2 * a * (∫ v, g v * maxwellian v) + a ^ 2 := by
  have he : (fun v => (g v - a) ^ 2 * maxwellian v) = fun v =>
      g v ^ 2 * maxwellian v - 2 * a * (g v * maxwellian v) + a ^ 2 * maxwellian v :=
    funext fun _ => by ring
  have h₁ := hj.const_mul (2 * a)
  have h₂ := maxwellian_integrable.const_mul (a ^ 2)
  rw [he, integral_add (hi.sub' h₁) h₂, integral_sub hi h₁, integral_const_mul,
    integral_const_mul, integral_maxwellian, mul_one]
  exact ⟨(hi.sub' h₁).add h₂, rfl⟩

private theorem deficit (hc : Continuous g) (hp : ∀ v, 0 ≤ g v)
    (hi : Integrable (fun v => g v ^ 2 * maxwellian v))
    (hm : (∫ v, g v ^ 2 * maxwellian v) ≤ 1) :
    Integrable (deviation g) ∧ (∫ v, deviation g v) ≤
      (1 - ∫ v, g v ^ 2 * maxwellian v) +
      ∫ v, ∫ w, (g v - g w) ^ 2 * maxwellian v * maxwellian w := by
  let a := ∫ v, g v * maxwellian v
  let b := ∫ v, g v ^ 2 * maxwellian v
  have hj := first_integrable hc hp hi
  have ha : 0 ≤ a := integral_nonneg fun v => mul_nonneg (hp v) (maxwellian_pos v).le
  have hd : (∫ v, deviation g v) = b - 2 * 1 * a + 1 ^ 2 := (centered hi hj 1).2
  have ha' : a ≤ 1 := by
    change b ≤ 1 at hm
    have hn : 0 ≤ ∫ v, deviation g v := integral_nonneg (deviation_nonneg g)
    linarith only [hd, hm, hn]
  have he (v : Velocity) :
      (∫ w, (g v - g w) ^ 2 * maxwellian v * maxwellian w) =
      b * maxwellian v - 2 * a * (g v * maxwellian v) + g v ^ 2 * maxwellian v := by
    have he' : (fun w => (g v - g w) ^ 2 * maxwellian v * maxwellian w) =
        fun w => maxwellian v * ((g w - g v) ^ 2 * maxwellian w) := funext fun _ => by ring
    rw [he', integral_const_mul, (centered hi hj (g v)).2]
    unfold a b
    ring
  refine ⟨(centered hi hj 1).1, ?_⟩
  simp_rw [he]
  have h₁ := maxwellian_integrable.const_mul b
  have h₂ := hj.const_mul (2 * a)
  rw [hd, integral_add (h₁.sub' h₂) hi, integral_sub h₁ h₂, integral_const_mul,
    integral_const_mul, integral_maxwellian]
  change b - 2 * 1 * a + 1 ^ 2 ≤ 1 - b + (b * 1 - 2 * a * a + b)
  nlinarith only [mul_le_mul_of_nonneg_left ha' ha]

def poincareCost : ℝ := 7 * (π / 2) ^ 2 + 4

theorem poincareCost_pos : 0 < poincareCost := by
  unfold poincareCost
  positivity

/-- The cutoff error in this inequality is just the lost mass. -/
theorem weighted_deficit (hc : ContDiff ℝ 1 g) (hp : ∀ v, 0 ≤ g v)
    (hi : Integrable (fun v => g v ^ 2 * maxwellian v))
    (hm : (∫ v, g v ^ 2 * maxwellian v) ≤ 1)
    (hw : Integrable (fun v => bracket v ^ 2 * deviation g v))
    (hD : Integrable (dirichlet g)) :
    (∫ v, bracket v ^ 2 * deviation g v) ≤
      7 * (1 - ∫ v, g v ^ 2 * maxwellian v) + poincareCost * ∫ v, dirichlet g v := by
  obtain ⟨ih,hh⟩ := deficit hc.continuous hp hi hm
  have hv := hh.trans (add_le_add le_rfl (maxwellian_poincare g hc hD))
  refine (weighted_deviation (hc.differentiable le_rfl) ih hw hD).trans ?_
  change (∫ v, deviation g v) ≤ _ + (π / 2) ^ 2 * ∫ v, dirichlet g v at hv
  unfold poincareCost
  linarith only [hv]

end FengWangKac.TruncatedGroundState
