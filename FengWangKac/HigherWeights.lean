import FengWangKac.Flux

/-!
# Scalar estimates for the second derivative commutators

The first derivative of the coefficient decays quadratically. Squaring
its bound and dividing by the cubic ellipticity weight leaves precisely
the inverse bracket in Lemma 2.8. This uses only the isotropic part of
the lower bound.
-/

noncomputable section
open Real

namespace FengWangKac.Higher

/-- The common factor for the four summands in the commutator. -/
def factor (A B G : ℝ) := 18 * A * (1 + G) + 9 * A + 8 * π * B * (1 + 2 * G ^ 2)

theorem factor_pos {A B G : ℝ} (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ G) :
    0 < factor A B G := by unfold factor; positivity

/-- The contribution of the differentiated reaction term after using
the one-bracket pointwise bound on the density. -/
theorem reaction_le {R f X B G : ℝ} (hr : 1 ≤ R) (hf : 0 ≤ f) (hx : 0 ≤ X)
    (hb : f * R ≤ B) :
    f * X + 2 * (f * (G * R)) * (f * (G * R)) ≤ B * (X / R + 2 * G ^ 2 * (R * f)) := by
  have hr' := zero_lt_one.trans_le hr
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  field_simp
  exact le_of_eq (by ring)

/-- Combine the bounds on the four summands. X and T denote the
square roots of the Hessian square and the weighted dissipation. -/
theorem combine {R f X T A B G : ℝ} (hr : 1 ≤ R) (hf : 0 ≤ f)
    (hx : 0 ≤ X) (ht : 0 ≤ T) (ha : 0 ≤ A) (hb : 0 ≤ B) (hg : 0 ≤ G) :
    9 * (A / R ^ 2 * (T + X * (G * R))) + 9 * (A / R ^ 2 * (T + X * (G * R))) +
      9 * (A / R ^ 3 * X) + 8 * π * (B * (X / R + 2 * G ^ 2 * (R * f))) ≤
      factor A B G * (T / R ^ 2 + X / R + R * f) := by
  have hr' := zero_lt_one.trans_le hr
  have hr3 : R ≤ R ^ 3 := le_self_pow₀ hr (by decide)
  have h3 := div_le_div_of_nonneg_left ha hr' hr3
  let z := T / R ^ 2 + X / R + R * f
  have h₁ : T / R ^ 2 ≤ z := by
    unfold z
    exact le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (by positivity)) (by positivity)
  have h₂ : X / R ≤ z := by
    unfold z
    exact le_add_of_le_of_nonneg
        (le_add_of_nonneg_left (by positivity)) (by positivity)
  have h₃ : R * f ≤ z := le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ 18 * A * (z + G * z) + 9 * A * z + 8 * π * (B * (z + 2 * G ^ 2 * z)) := by
      refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add h₂ (mul_le_mul_of_nonneg_left h₃
          (by positivity))) hb) (by positivity))
      · apply le_trans _ (mul_le_mul_of_nonneg_left
          (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hg)) (show 0 ≤ 18 * A by positivity))
        exact le_of_eq (by field_simp; ring)
      · calc
          _ ≤ 9 * (A / R * X) := by gcongr
          _ = 9 * A * (X / R) := by ring
          _ ≤ 9 * A * z := by gcongr
    _ = _ := by unfold factor z; ring

/-- Constant in the differential inequality after summing over 9 entries. -/
def cost (C c : ℝ) := (9 * C) ^ 2 / c + 27 * C

theorem cost_pos {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : 0 < cost C c := by
  unfold cost
  positivity

theorem absorb {R f X T C c : ℝ} (hr : 0 < R) (hC : 0 < C) (hc : 0 < c) :
    9 * (2 * X * (C * (T / R ^ 2 + X / R + R * f))) ≤
      c / R ^ 3 * T ^ 2 + cost C c * (X ^ 2 / R + R ^ 3 * f ^ 2) := by
  have h₁ : 0 ≤ (c * T - 9 * C * R * X) ^ 2 / (c * R ^ 3) := by positivity
  have h₂ : 0 ≤ 9 * C * (X - R ^ 2 * f) ^ 2 / R := by positivity
  have h₃ : 0 ≤ ((9 * C) ^ 2 / c + 18 * C) * (R ^ 3 * f ^ 2) := by positivity
  rw [← sub_nonneg]
  convert add_nonneg (add_nonneg h₁ h₂) h₃ using 1
  unfold cost
  field_simp
  ring

end FengWangKac.Higher
