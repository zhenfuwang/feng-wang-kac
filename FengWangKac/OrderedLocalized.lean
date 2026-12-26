import FengWangKac.OrderedEnergy
import FengWangKac.HigherLocalized

/-!
# Weighted differential inequalities at two adjacent orders

The localization estimate is applied to the entire ordered tensor.
In the lower-order inequality the cutoff is identically one, so the
negative term controls the uncut tensor at the next order.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.Ordered
open Higher Bernstein

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {m : ℕ}
  {t : ℝ} {v : Velocity} {G C A D : ℝ} {χ : Velocity → ℝ}

def Differential (m : ℕ) (C : ℝ) (u : ℝ → Velocity → ℝ)
    (σ : ℝ → Velocity → DiffusionFrame) : Prop :=
  ∀ t, 0 < t → ∀ v, higherOperator (σ t v) (8 * π * u t v)
    (fun s x => orderedSquare m (u s) x / u s x) t v ≤
    -(orderedDissipation m (σ t v) (u t) v / u t v) +
    C * (orderedSquare m (u t) v / u t v / bracket v + bracket v ^ (2*m-1) * u t v)

def weight (m : ℕ) (χ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) (x : Velocity) :=
  weightedCutoff m χ x * ratio m (u t) x

def scaled (m : ℕ) (u : ℝ → Velocity → ℝ) (t : ℝ) (x : Velocity) :=
  ratio m (u t) x / bracket x ^ (2*m)

theorem weight_eq (m : ℕ) (χ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) (x : Velocity) :
    weight m χ u t x = χ x * scaled m u t x := by
  unfold weight weightedCutoff scaled
  ring

theorem ratio_time (m : ℕ) (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (hp : ∀ x, 0 < u t x) (v : Velocity) :
    DifferentiableAt ℝ (fun s => ratio m (u s) v) t :=
  (square_time m hu ht v).div ((h.time t ht v).pow 2) (pow_ne_zero _ (hp v).ne')

theorem Differential.localized (hb : Differential m C u σ) (hm : 0 < m)
    (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (hp : ∀ x, 0 < u t x) (hs : ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hχ : ContDiff ℝ ∞ χ) (hw : 0 < χ v) (hw' : χ v ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hwt : WeightEstimate m A G D (weightedCutoff m χ))
    (hS : ∀ w, frameQuadratic (σ t v) w ≤ A / bracket v * ‖w‖ ^ 2) :
    scoreOperator (σ t v) (logGradient (u t) v) (weight m χ u) t v ≤
      -(weightedCutoff m χ v * energy m (σ t v) (u t) v / 2) +
      (C + 9 * D) * (scaled m u t v + 1) / bracket v := by
  have hf := smooth_space hu ht
  have h₁ := ratio_inequality h hu ht hp (hb t ht v)
  refine localized_squares (u := fun s => ratio m (u s)) hχ hw hw' hC hD hwt hS hs
    (ratio_smooth m hf hp) (ratio_time m h hu ht hp v) (entry (u t))
    (fun I => (entry_smooth hf hp I).differentiable (by simp) v) (ratio_eq m _) rfl ?_
  have he : bracket v ^ (2*m) / bracket v = bracket v ^ (2*m-1) := by
    rw [div_eq_iff (bracket_pos v).ne',← pow_succ,Nat.sub_add_cancel (by omega)]
  rwa [he]

theorem absorption {R E X Y c B Z : ℝ} (m : ℕ)
    (hr : 0 < R) (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : 0 ≤ X) (hx' : X / R ^ (2*m) ≤ B) (hz : Z ≤ G ^ 2 * R ^ 2)
    (he : c / R ^ 3 * (Y - 2 * Z * X) ≤ 2 * E) :
    -(1 / R ^ (2*m) * E / 2) + (C + 9 * D) * (X / R ^ (2*m) + 1) / R ≤
      (-(c / 4) * (Y / R ^ (2*(m+1))) + ((C + 9 * D) * (B + 1) + c / 2 * G ^ 2 * B)) / R := by
  have h₁ := (div_le_iff₀ (by positivity)).mp hx'
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul hz h₁ hx (by positivity)) hc.le
  have h₃ : -(1 / R ^ (2*m) * E / 2) ≤
      (-(c / 4) * (Y / R ^ (2*(m+1))) + c / 2 * G ^ 2 * B) / R := by
    rw [show 2*(m+1) = 2*m+2 by omega,pow_add]
    field_simp at he ⊢
    linarith only [he,h₂]
  have h₄ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right hx' 1) (by positivity : 0 ≤ C + 9 * D)) hr.le
  exact (add_le_add h₃ h₄).trans_eq (by ring)

end FengWangKac.Ordered
