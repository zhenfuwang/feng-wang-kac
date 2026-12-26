import FengWangKac.BernsteinDerivative
import FengWangKac.HigherQuotient

/-!
# Ordered derivatives of the classical equation

A list of velocity directions records an ordered multi-index. The
directions need not be distinct or belong to the standard basis.
Space-time smoothness permits commuting the time derivative to the
inside of the list.
-/

noncomputable section
open Real Set
open scoped InnerProductSpace ContDiff Topology

namespace FengWangKac
open Bernstein

def orderedDerivative : List Velocity → (Velocity → ℝ) → Velocity → ℝ
  | [], f => f
  | p :: I, f => D p (orderedDerivative I f)

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {t : ℝ}

theorem smooth_orderedDerivative (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (I : List Velocity) : ContDiffOn ℝ ∞
      (fun z : ℝ × Velocity => orderedDerivative I (u z.1) z.2) (Ioi 0 ×ˢ univ) := by
  induction I with
  | nil => exact hu
  | cons p I ih =>
    have he := (smooth_joint_gradient ih).inner ℝ (contDiffOn_const (c := p))
    simp only [gradient_inner] at he
    exact he

theorem ordered_time_diff (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (I : List Velocity) (v : Velocity) :
    DifferentiableAt ℝ (fun s => orderedDerivative I (u s) v) t := by
  have h := (smooth_at (smooth_orderedDerivative hu I) ht v).differentiableAt (by simp)
  exact h.comp t (f := fun s => (s,v)) (differentiableAt_id.prodMk (differentiableAt_const _))

theorem ordered_time_derivative (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (I : List Velocity) (v : Velocity) :
    deriv (fun s => orderedDerivative I (u s) v) t =
      orderedDerivative I (fun x => deriv (fun s => u s x) t) v := by
  induction I generalizing v with
  | nil => rfl
  | cons p I ih =>
    have hg := smooth_orderedDerivative hu I
    have hd := time_gradient_diff hg ht v
    have h := (hd.hasDerivAt.inner ℝ (hasDerivAt_const t p)).deriv
    rw [inner_zero_right, zero_add, time_space hg ht] at h
    have he : (fun x => deriv (fun s => orderedDerivative I (u s) x) t) =
        orderedDerivative I (fun x => deriv (fun s => u s x) t) := funext ih
    simp only [gradient_inner, he] at h
    exact h

theorem IsClassicalLandauSolution.ordered_equation (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (I : List Velocity) (v : Velocity) :
    deriv (fun s => orderedDerivative I (u s) v) t =
      orderedDerivative I (fun x => frameLaplacian (σ t x) (u t) x + 8 * π * u t x ^ 2) v := by
  rw [ordered_time_derivative hu ht]
  simp_rw [h.equation t ht]

/-- Lemma 2.8 before expanding the commutator, for every ordered derivative. -/
theorem IsClassicalLandauSolution.ordered_quotient (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (hp : ∀ x, 0 < u t x) (I : List Velocity) (v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v)
      (fun s x => orderedDerivative I (u s) x ^ 2 / u s x) t v =
      -2 / u t v * frameQuadratic (σ t v) (higherTheta (u t) (orderedDerivative I (u t)) v) +
      2 / u t v * orderedDerivative I (u t) v *
        higherOperator (σ t v) (8 * π * u t v) (fun s => orderedDerivative I (u s)) t v := by
  have hc : ContDiff ℝ ∞ (orderedDerivative I (u t)) :=
    smooth_space (smooth_orderedDerivative hu I) ht
  exact h.higher_quotient (g := fun s => orderedDerivative I (u s)) ht hp
    (hc.of_le (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top)))
    (ordered_time_diff hu ht I v)

end FengWangKac
