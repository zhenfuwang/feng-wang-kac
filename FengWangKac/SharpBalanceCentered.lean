import FengWangKac.SharpCrossCoercive
import FengWangKac.SharpDualRate

/-! # A common budget for the gradient and its two-point differences -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}

open Cross

variable {K : ℝ}

def budget (N : ℕ) (K D : ℝ) := (K * (√D + 1/(N:ℝ)^2))^2

theorem le_budget (N : ℕ) (hK : 1 ≤ K) (hD : 0 ≤ D) : D ≤ budget N K D := by
  have he : √D ≤ K * (√D + 1/(N:ℝ)^2) :=
    (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hK)
  exact (sq_sqrt hD).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) he _)

theorem centered (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hb : Integrable (fun v => bracket v^8 * g v))
    (hi : Integrable (fun v => ‖First.phi g f v‖^4) (h.profile.toPositiveDensity.law : Measure Velocity))
    (hj : Integrable (fun v => ‖First.phi g f v‖^8 * g v))
    (hK : 1 ≤ K) {W : Velocity → ℝ}
    (hw : DifferenceBound N r f g (First.phi g f) W (budget N K D)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    IntegralBound P (centeredTerms μ f (First.phi g f) (shiftScore f A))
      (centeredCost l L G H M r * K * (1+√(First.loss P f (shiftScore f A) p)) *
        (√D + 1/(N:ℝ)^2)) := by
  intro μ
  have ht : Observable P f g (First.phi g f) (budget N K D) :=
    { t with bound := t.bound.trans (le_budget N hK (t.nonneg h.profile.toPositiveDensity)) }
  have hs := First.psi_smooth hg hf t.pos h.profile.pos
  have he := First.gradient_psi (hg.differentiable (by simp)) h.diff t.pos h.profile.pos
  refine (h.centered_rate ht hw (hf.of_le (by simp)) hs he hi hb hj).mono ?_
  rw [budget,sqrt_sq (by positivity)]
  exact le_of_eq (by ring)

end FengWangKac.Sharp.Balance
