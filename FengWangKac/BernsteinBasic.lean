import FengWangKac.BarrierLandau
import FengWangKac.Initial

/-!
# The Bernstein auxiliary function

Definitions for Lemma 2.3. The diffusion frame, velocity score and
denominator are frozen when applying the operator at a space-time point.
-/

noncomputable section
open Real
open scoped InnerProductSpace

namespace FengWangKac

/-- Bilinear form associated with the diffusion matrix. -/
def frameBilinear (σ : DiffusionFrame) (p q : Velocity) :=
  ∑ k, ⟪p, σ k⟫_ℝ * ⟪q, σ k⟫_ℝ

/-- Contraction of a linear operator with the diffusion matrix. -/
def frameHessian (σ : DiffusionFrame) (H : Velocity →L[ℝ] Velocity) :=
  ∑ k, ⟪H (σ k), σ k⟫_ℝ

theorem frameBilinear_self (σ : DiffusionFrame) (p : Velocity) :
    frameBilinear σ p p = frameQuadratic σ p := by
  simp only [frameBilinear, frameQuadratic, sq]

theorem frameBilinear_comm (σ : DiffusionFrame) (p q : Velocity) :
    frameBilinear σ p q = frameBilinear σ q p := by
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def bernsteinY (U : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  U - log (f v)

def bernsteinPsi (U : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  ‖logGradient f v‖ ^ 2 / bernsteinY U f v

/-- The left-hand side of Lemma 2.3, including the additional first-order term. -/
def bernsteinOperator (σ : DiffusionFrame) (p : Velocity) (Y : ℝ)
    (g : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  deriv (fun s => g s v) t - frameLaplacian σ (g t) v -
    (2 - 2 / Y) * frameBilinear σ p (gradient (g t) v)

end FengWangKac
