import FengWangKac.GroundStateBasic

/-!
# From a two-point Poincaré bound to the distance from one

For a nonnegative function of unit Gaussian second moment the mean is
between zero and one. The integral of its squared difference from one
is at most the integral of its squared two-point difference.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.GroundState

variable {g : Velocity → ℝ}

private theorem first_moment (h : Continuous g) (hp : ∀ v, 0 ≤ g v)
    (hi : Integrable (fun x => g x ^ 2 * maxwellian x)) :
    Integrable (fun x => g x * maxwellian x) := by
  refine (hi.add maxwellian_integrable).mono'
    (h.mul maxwellian_smooth.continuous).aestronglyMeasurable ?_
  filter_upwards with x
  have hm := (maxwellian_pos x).le
  rw [Real.norm_of_nonneg (mul_nonneg (hp x) hm)]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right (show g x ≤ g x ^ 2 + 1 by
      nlinarith only [sq_nonneg (g x - 1), sq_nonneg (g x)]) hm

private theorem centered (hi : Integrable (fun x => g x ^ 2 * maxwellian x))
    (h₁ : Integrable (fun x => g x * maxwellian x))
    (h₂ : (∫ x, g x ^ 2 * maxwellian x) = 1) (a : ℝ) :
    Integrable (fun x => (g x - a) ^ 2 * maxwellian x) ∧
    (∫ x, (g x - a) ^ 2 * maxwellian x) =
      1 - 2 * a * (∫ x, g x * maxwellian x) + a ^ 2 := by
  have he : (fun x => (g x - a) ^ 2 * maxwellian x) = fun x =>
      g x ^ 2 * maxwellian x - 2 * a * (g x * maxwellian x) + a ^ 2 * maxwellian x :=
    funext fun _ => by ring
  have h₃ := h₁.const_mul (2 * a)
  have h₄ := maxwellian_integrable.const_mul (a ^ 2)
  rw [he, integral_add (hi.sub' h₃) h₄, integral_sub hi h₃, integral_const_mul,
    integral_const_mul, h₂, integral_maxwellian, mul_one]
  exact ⟨(hi.sub' h₃).add h₄,rfl⟩

theorem deviation_le_variance (h : Continuous g) (hp : ∀ v, 0 ≤ g v)
    (hi : Integrable (fun x => g x ^ 2 * maxwellian x))
    (h₂ : (∫ x, g x ^ 2 * maxwellian x) = 1) :
    Integrable (deviation g) ∧ (∫ x, deviation g x) ≤
      ∫ x, ∫ y, (g x - g y) ^ 2 * maxwellian x * maxwellian y := by
  let m := ∫ x, g x * maxwellian x
  have h₁ := first_moment h hp hi
  have hm : 0 ≤ m := integral_nonneg fun x => mul_nonneg (hp x) (maxwellian_pos x).le
  have hdev : (∫ x, deviation g x) = 1 - 2 * 1 * m + 1 ^ 2 := (centered hi h₁ h₂ 1).2
  have hm' : m ≤ 1 := by
    have hz : 0 ≤ ∫ x, deviation g x := integral_nonneg (deviation_nonneg g)
    linarith only [hdev,hz]
  have he (x : Velocity) :
      (∫ y, (g x - g y) ^ 2 * maxwellian x * maxwellian y) =
      maxwellian x - 2 * m * (g x * maxwellian x) + g x ^ 2 * maxwellian x := by
    have he' : (fun y => (g x - g y) ^ 2 * maxwellian x * maxwellian y) = fun y =>
        maxwellian x * ((g y - g x) ^ 2 * maxwellian y) := funext fun _ => by ring
    rw [he', integral_const_mul, (centered hi h₁ h₂ (g x)).2]
    unfold m
    ring
  refine ⟨(centered hi h₁ h₂ 1).1,?_⟩
  simp_rw [he]
  have h₃ := h₁.const_mul (2 * m)
  rw [hdev, integral_add (maxwellian_integrable.sub' h₃) hi, integral_sub maxwellian_integrable h₃,
    integral_const_mul, h₂, integral_maxwellian]
  change 1 - 2 * 1 * m + 1 ^ 2 ≤ 1 - 2 * m * m + 1
  nlinarith only [mul_le_mul_of_nonneg_left hm' hm]

end FengWangKac.GroundState
