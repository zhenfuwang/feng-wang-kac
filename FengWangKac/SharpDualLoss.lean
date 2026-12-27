import FengWangKac.SharpDualLikelihood
import FengWangKac.SharpDualBalanced
import FengWangKac.SharpFirstEvolution
import FengWangKac.SharpSmoothMixed

/-! # Power dissipation and dual costs under a common reference measure -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost

variable {n : ℕ} {P R : Configuration n → ℝ} {f : Velocity → ℝ}
  {A : Configuration n → Configuration n} {hf : PositiveDensity f} {p : ℝ}

def action (R : Configuration n → ℝ) (A : Configuration n → Configuration n)
    (p : ℝ) (V : Configuration n) := collisionForm V (p • A V) * R V ^ p / 4

def expense (R : Configuration n → ℝ) (a : ℝ) (C : Configuration n → Configuration n)
    (V : Configuration n) := R V ^ a * dualCost V (C V)

theorem Likelihood.action_eq (h : Likelihood hf P R)
    (hi : Integrable (powerLossDensity P (tensorDensity f) A p)) :
    let μ := law (hf.law : Measure Velocity) n
    Integrable (action R A p) μ ∧ (∫ V, action R A p V ∂μ) = First.loss P f A p := by
  intro μ
  have he : action R A p =ᵐ[μ] action (labelRatio P f) A p := by
    filter_upwards [h.repr] with V hv
    rw [action,action,hv]
  rw [integrable_congr he,integral_congr_ae he]
  have ht : μ = weighted volume (tensorDensity f) := (hf.tensor_law n).symm
  have hp := ae_of_all volume fun V : Configuration n => (tensorDensity_pos hf.pos V).le
  have eq : (fun V => tensorDensity f V * action (labelRatio P f) A p V) =
      powerLossDensity P (tensorDensity f) A p := by
    funext V
    unfold action powerLossDensity powerDensity labelRatio
    ring
  rw [ht,integrable_weighted (tensorDensity_integrable hf.integrable) hp,
    integral_weighted (tensorDensity_integrable hf.integrable) hp,eq]
  exact ⟨hi,rfl⟩

theorem action_nonneg {V : Configuration n} (hv : 0 ≤ R V) (A : Configuration n → Configuration n)
    (p : ℝ) : 0 ≤ action R A p V :=
  div_nonneg (mul_nonneg (collisionForm_nonneg _ _) (Real.rpow_nonneg hv p)) (by norm_num)

theorem expense_nonneg {V : Configuration n} (hv : 0 ≤ R V) (a : ℝ)
    (C : Configuration n → Configuration n) : 0 ≤ expense R a C V :=
  mul_nonneg (Real.rpow_nonneg hv a) (dualCost_nonneg _ _)

theorem product_bound {x u c b : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hc : 0 ≤ c) (hb : b^2 ≤ 14 * u * c) :
    (x * b)^2 ≤ 56 * (p^2 * u * x^p / 4) * (x^(2-p) * c) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [zero_mul,zero_pow (by decide : 2 ≠ (0:ℕ))]
    positivity
  have he : x^p * x^(2-p) = x^2 := by
    rw [← rpow_add h,add_sub_cancel,Real.rpow_two]
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  calc
    _ ≤ p^2 * (x^2 * (14 * u * c)) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp)
    _ = _ := by rw [← he]; ring

theorem weighted_balance {C D : Configuration n → Configuration n} {V : Configuration n}
    (hn : 0 < n) (hp : 1 ≤ p) (he : 0 < ell V) (hv : 0 ≤ R V)
    (hb : modeSum V (C V) = modeSum V (D V)) (A : Configuration n → Configuration n) :
    (R V * (pairing (A V) (C V) - pairing (A V) (D V)))^2 ≤
      56 * action R A p V * (expense R (2-p) C V + expense R (2-p) D V) := by
  rw [action,ims_collisionForm_smul,expense,expense,← mul_add]
  exact product_bound hp hv (collisionForm_nonneg _ _)
    (add_nonneg (dualCost_nonneg _ _) (dualCost_nonneg _ _))
    (balanced_bound V _ _ _ hn he hb)

end FengWangKac.Sharp.DualFlux
