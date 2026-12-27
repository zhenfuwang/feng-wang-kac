import FengWangKac.SharpDualInput
import FengWangKac.SharpDualTwoGroups

/-! # The centered Coulomb pair estimate before division by the particle count -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

structure DifferenceBound (N r : ℕ) (f g : Velocity → ℝ) (φ : Velocity → Velocity)
    (W : Velocity → ℝ) (D : ℝ) : Prop where
  meas : Measurable W
  pos : ∀ v, 0 ≤ W v
  diff : ∀ v w, ‖φ v-φ w‖ ≤ ‖v-w‖*(W v+W w)
  int : Integrable (fun v => W v^2 * (g v + f v))
  bound : shortScale N r * (∫ v, W v^2 * (g v + f v)) ≤ D

theorem Frame.field_cost {W : Velocity → ℝ} (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (w : DifferenceBound N r f g φ W D) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    ExpenseBound μ R (2-p) (field μ φ) (2 * testCost l L r * D) := by
  intro μ
  obtain ⟨hi,hb⟩ := t.budget h
  obtain ⟨hj,hc⟩ := h.ratio.budget h.positive h.int h.pair.nonneg h.symm t.marginal
    t.int (w.meas.pow_const 2) (fun _ => sq_nonneg _) t.pos w.int le_rfl
  have ht := lifted_estimate h.lower h.upper h.profile (sub_nonneg.mpr h.subquad)
    h.order h.match_order (by linarith [h.size,Nat.cast_nonneg (α := ℝ) r])
    t.cont w.meas w.pos w.diff hi hj hb hc
  obtain ⟨it,bt⟩ := ht.expense_bound t.cont.measurable
  refine ⟨field_measurable t.cont.measurable,it,bt.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl w.bound)
    (testCost_pos _ _ _).le).trans_eq (by ring)

def modeCost (l L G : ℝ) (r : ℕ) := groupCost l L G r * (6 * farCost l L 1)

theorem Frame.primary {W : Velocity → ℝ} (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (w : DifferenceBound N r f g φ W D) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let b := modeCost l L G r * D
    ActionBound P (shiftScore f A) (field μ φ)
      (√(56 * First.loss P f (shiftScore f A) p * (2 * testCost l L r * D + 4*b)) +
        8 * √(M*b)) := by
  intro μ b
  obtain ⟨hi,hz,hb⟩ := mode_budget h.lower h.upper h.profile h.ratio h.positive h.int
    h.pair.nonneg h.symm t.marginal t.int t.mass t.pos t.cont t.cost_int t.bound
  have he : b = groupCost l L G r * (6 * farCost l L 1 * D) := by
    unfold b modeCost
    ring
  rw [he]
  exact h.centered_action (h.field_cost t w) (modeResponse_measurable t.cont.measurable)
    (t.mode_fourth h) (field_balance h.two μ φ) hi hz hb

end FengWangKac.Sharp.DualFlux
