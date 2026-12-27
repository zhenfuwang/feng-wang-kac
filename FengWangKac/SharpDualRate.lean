import FengWangKac.SharpSkewCancellation
import FengWangKac.SharpDualPrimaryRate

/-! # Both centered terms in the first marginal entropy balance -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

def centeredTerms (μ : Measure Velocity) (f : Velocity → ℝ) (φ : Velocity → Velocity)
    (S : Configuration N → Configuration N) (V : Configuration N) :=
  pairing (S V) (field μ φ V) + totalPairs (scalarRows μ (Skew.transport f φ) V)

def centeredCost (l L G H M : ℝ) (r : ℕ) :=
  primaryCost l L G M r + 4 * √(M * scalarCost l L G H r) + 4 * tertiaryCost l L G H M r

theorem centeredCost_nonneg (l L G H M : ℝ) (r : ℕ) : 0 ≤ centeredCost l L G H M r := by
  have := primaryCost_nonneg l L G M r
  have := tertiaryCost_nonneg l L G H M r
  unfold centeredCost
  positivity

theorem IntegralBound.add {X Y : Configuration N → ℝ} (h : IntegralBound P X B)
    (k : IntegralBound P Y D) : IntegralBound P (fun V => X V + Y V) (B+D) := by
  constructor
  · simp_rw [add_mul]
    exact h.int.add'' k.int
  · simp_rw [add_mul]
    rw [integral_add h.int k.int]
    exact (abs_add_le _ _).trans (add_le_add h.bound k.bound)

theorem Frame.centered_rate {W ψ : Velocity → ℝ} (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (w : DifferenceBound N r f g φ W D)
    (hs : ContDiff ℝ 1 f) (hψ : ContDiff ℝ ∞ ψ) (he : gradient ψ = φ)
    (ht : Integrable (fun v => ‖φ v‖^4) (h.profile.toPositiveDensity.law : Measure Velocity))
    (hx : Integrable (fun v => bracket v^8 * g v)) (hy : Integrable (fun v => ‖φ v‖^8 * g v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    IntegralBound P (centeredTerms μ f φ (shiftScore f A))
      (centeredCost l L G H M r * (1+√(First.loss P f (shiftScore f A) p)) * √D) := by
  intro μ
  have hu := h.primary_rate t w
  have hv := Skew.centered_bound h t hs hψ he ht hx hy
  have hc : IntegralBound P (fun V => pairing (shiftScore f A V) (field μ φ V))
      (primaryCost l L G M r * (1+√(First.loss P f (shiftScore f A) p)) * √D) :=
    ⟨hu.int,hu.bound⟩
  refine (hc.add hv).mono ?_
  unfold centeredCost
  linarith only [show 0 ≤ √(M*scalarCost l L G H r) *
    √(First.loss P f (shiftScore f A) p) * √D by positivity]

end FengWangKac.Sharp.DualFlux
