import FengWangKac.SharpDualTwistPair
import FengWangKac.SharpDualTwistFourth
import FengWangKac.SharpDualTwistGroup
import FengWangKac.SharpDualAction

/-! # The skew score action with a disjoint compensation sample -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


def tertiaryCost (l L G H M : ℝ) (r : ℕ) :=
  √(56 * (twistCost l L G H r + chargeCost l L G H r)) +
    4 * √(M * chargeCost l L G H r)

theorem tertiaryCost_nonneg (l L G H M : ℝ) (r : ℕ) : 0 ≤ tertiaryCost l L G H M r := by
  unfold tertiaryCost
  positivity

private theorem tertiary_factor {x a b : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ D) :
    √(56 * x * (a*D + b*D)) + 4 * √(M*(b*D)) ≤
      (√(56 * (a + b)) + 4*√(M*b)) * (1+√x) * √D := by
  rw [show 56 * x * (a*D + b*D) = x*(56*(a+b))*D by ring,
    ← mul_assoc M,sqrt_mul' _ hd,sqrt_mul hx,sqrt_mul' _ hd,← mul_assoc,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  nlinarith only [sqrt_nonneg (56*(a+b)),mul_nonneg (sqrt_nonneg (M*b)) (sqrt_nonneg x)]

theorem Frame.twist_action (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (d : Layout N n k)
    (hn : 0 < n) (hk : N/3 ≤ k) (hs : N ≤ 4*k) (hnk : n ≤ k)
    (hx : Integrable (fun v => bracket v^8 * g v))
    (hy : Integrable (fun v => ‖φ v‖^8 * g v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    ActionBound P (shiftScore f A) (twistField d μ φ)
      (tertiaryCost l L G H M r * (1+√(First.loss P f (shiftScore f A) p)) * √D) := by
  intro μ
  have ht := h.charge_group t d hn hk hs hnk
  have hc := h.compensator_action ht hk (h.charge_fourth t d hx hy)
  have hu := h.twist_expense t d hn hk hs
  have he : ∀ᵐ V ∂law μ N, modeSum V (twistField d μ φ V) =
      modeSum V (compensator (trailing d) 0 (twistCharge μ φ) V) := by
    filter_upwards [ht.active_pos] with V hv
    rw [twist_balance,compensator_balances _ _ hv]
  exact (h.compare hu ht.dual he hc).mono
    (tertiary_factor (First.loss_nonneg h.pair _ _) (t.nonneg h.profile.toPositiveDensity))

theorem Frame.tertiary_rate (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (hx : Integrable (fun v => bracket v^8 * g v))
    (hy : Integrable (fun v => ‖φ v‖^8 * g v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    IntegralBound P (fun V => totalPairs (twistPairs μ φ (shiftScore f A) V))
      (4 * (tertiaryCost l L G H M r * (1+√(First.loss P f (shiftScore f A) p)) * √D)) := by
  intro μ
  have ht := h.third
  obtain ⟨hn,hs,hk,⟨e⟩⟩ := layout_sizes (N := N) (by omega)
  refine total_of_cross h.two hn hs e ?_
  intro d
  have hu := h.twist_action t d hn hk (by omega) hk hx hy
  constructor
  · simp_rw [twistPairs_eq]
    exact hu.int
  · simp_rw [twistPairs_eq]
    exact hu.bound

end FengWangKac.Sharp.DualFlux
