import FengWangKac.SharpDualPrimary

/-! # Factoring the power dissipation out of the primary duality estimate -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

def primaryCost (l L G M : ℝ) (r : ℕ) :=
  √(56 * (2 * testCost l L r + 4 * modeCost l L G r)) +
    8 * √(M * modeCost l L G r)

theorem primaryCost_nonneg (l L G M : ℝ) (r : ℕ) : 0 ≤ primaryCost l L G M r := by
  unfold primaryCost
  positivity

theorem Frame.primary_rate {W : Velocity → ℝ} (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (w : DifferenceBound N r f g φ W D) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    ActionBound P (shiftScore f A) (field μ φ)
      (primaryCost l L G M r * (1 + √(First.loss P f (shiftScore f A) p)) * √D) := by
  intro μ
  refine (h.primary t w).mono ?_
  have hd := t.nonneg h.profile.toPositiveDensity
  have hx := First.loss_nonneg h.pair (shiftScore f A) p
  let x := First.loss P f (shiftScore f A) p
  let b := modeCost l L G r
  let a := 56 * (2 * testCost l L r + 4 * b)
  change √(56 * x * (2 * testCost l L r * D + 4*(b*D))) + 8 * √(M*(b*D)) ≤
    (√a + 8*√(M*b)) * (1+√x) * √D
  rw [show 56 * x * (2 * testCost l L r * D + 4*(b*D)) = x*a*D by unfold a; ring,
    ← mul_assoc M,sqrt_mul' _ hd,sqrt_mul hx,sqrt_mul' _ hd,← mul_assoc,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  nlinarith only [sqrt_nonneg a,mul_nonneg (sqrt_nonneg (M*b)) (sqrt_nonneg x)]

end FengWangKac.Sharp.DualFlux
