import FengWangKac.SharpDualAction
import FengWangKac.SharpDualFourth

/-! # Matching all affine moments by two complementary compensators -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

variable {U : Velocity → AffineMode}

theorem opposite_balance (e : Split N n m) (U : Velocity → AffineMode)
    (V : Configuration N) (ha : 0 < ell (active e V)) (hb : 0 < ell (active (flip e) V)) :
    modeSum V ((compensator e 0 (opposite n U) +
      compensator (flip e) 0 (opposite m U)) V) = -(∑ i, U (V i)) := by
  rw [Pi.add_apply,modeSum_add,compensator_balances _ _ ha,compensator_balances _ _ hb,
    sum_parts e,neg_add]
  rfl

theorem Frame.two_groups (h : Frame l L G H p M r f P R A)
    (hc : ExpenseBound (h.profile.toPositiveDensity.law : Measure Velocity) R (2-p) C D)
    (hu : Measurable U) (h4 : ∀ i, Integrable (fun V => ‖U (V i)‖^4 * P V))
    (he : ∀ V, modeSum V (C V) = -(∑ i, U (V i)))
    (hn : N/3 ≤ n) (hm : N/3 ≤ m)
    (ha : GroupBound e (h.profile.toPositiveDensity.law : Measure Velocity) R (2-p) f
      (opposite n U) B)
    (hb : GroupBound (flip e) (h.profile.toPositiveDensity.law : Measure Velocity) R (2-p) f
      (opposite m U) B) :
    ActionBound P (shiftScore f A) C
      (√(56 * First.loss P f (shiftScore f A) p * (D+4*B)) + 8 * √(M*B)) := by
  have ia := h.compensator_action ha hm (opposite_fourth e h.int h.pair.nonneg hu h4)
  have ib := h.compensator_action hb hn (opposite_fourth (flip e) h.int h.pair.nonneg hu h4)
  have ht := ha.dual.add hb.dual h.ratio.meas h.ratio.pos
  rw [show 4*B = 2*(B+B) by ring,show 8 * √(M*B) = 4 * √(M*B) + 4 * √(M*B) by ring]
  refine h.compare hc ht ?_ (ia.add ib)
  filter_upwards [ha.active_pos,hb.active_pos] with V hv hV
  rw [he,opposite_balance e U V hv hV]

theorem Frame.centered_action (h : Frame l L G H p M r f P R A)
    (hc : ExpenseBound (h.profile.toPositiveDensity.law : Measure Velocity) R (2-p) C D)
    (hu : Measurable U) (h4 : ∀ i, Integrable (fun V => ‖U (V i)‖^4 * P V))
    (he : ∀ V, modeSum V (C V) = -(∑ i, U (V i)))
    (hi : Integrable U (h.profile.toPositiveDensity.law : Measure Velocity))
    (hz : (∫ x, U x ∂(h.profile.toPositiveDensity.law : Measure Velocity)) = 0)
    (hb : Budget (law (h.profile.toPositiveDensity.law : Measure Velocity) N) R
      (fun i V => ‖U (V i)‖^2) B) :
    let b := groupCost l L G r * B
    ActionBound P (shiftScore f A) C
      (√(56 * First.loss P f (shiftScore f A) p * (D+4*b)) + 8 * √(M*b)) := by
  let e : Split N (N/2) (N-N/2) := finSumFinEquiv.trans (finCongr (by omega))
  have ht {n m : ℕ} (d : Split N n m) (hn : n ≤ N) (hm : N/3 ≤ m) :
      GroupBound d (h.profile.toPositiveDensity.law : Measure Velocity) R (2-p) f
        (opposite n U) (groupCost l L G r * B) := by
    have hs := h.third
    have hk : N ≤ 4*m := by omega
    have hl : (↑(N/3) : ℝ) ≤ m := by exact_mod_cast hm
    exact opposite_bound d h.lower h.upper h.profile h.diff h.flux
      (sub_nonneg.mpr h.subquad) h.order h.match_order h.positive hk (by omega)
      (by linarith [h.size,Nat.cast_nonneg (α := ℝ) r]) hb hu hi hz
  exact h.two_groups hc hu h4 he (by omega : N/3 ≤ N/2) (by omega : N/3 ≤ N-N/2)
    (ht e (by omega) (by omega)) (ht (flip e) (by omega) (by omega))

end FengWangKac.Sharp.DualFlux
