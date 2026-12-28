import FengWangKac.BoltzmannCurvatureAverages

/-! # Controlling the contrast by the mean square tangential derivative -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Curvature
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Appendix.Regularized Appendix.Regularized.Transport Higher

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
variable {U₀ V₀ : Frame} {F₀ : Velocity → Velocity → ℝ} {d₁ d₂ : Direction} {i : Fin 3}

def jump (g : Velocity → ℝ) (v w : Velocity) := (root g w - root g v)^2
def energy (g : Velocity → ℝ) (v w : Velocity) := speed g v w ^ 2

theorem jump_cont (hg : ContDiff ℝ 2 g) : Continuous (Function.uncurry (jump g)) := by
  have hc := hg.continuous
  unfold Function.uncurry jump root
  fun_prop

theorem energy_cont (hg : ContDiff ℝ 2 g) : Continuous (Function.uncurry (energy g)) :=
  (speed_cont hg).pow 2

theorem difference (hg : ContDiff ℝ 2 g) (he : ∀ v, g (-v) = g v) (s : ℝ) :
    mean (jump g) pole (Boltzmann.circle s) ≤ sin s^2 * mean (energy g) pole equator := by
  have hh := integral_mono (between_int (jump_cont hg) s)
    ((between_int (energy_cont hg) (π/2)).const_mul (sin s^2))
    (fun U => orbit_bound hg he U s)
  have he' : Boltzmann.circle (π/2) = (equator : Velocity) := by simp [Boltzmann.circle]
  rw [integral_const_mul,between_eq (jump_cont hg),between_eq (energy_cont hg),he',
    mul_left_comm (sin s^2)] at hh
  exact (mul_le_mul_iff_right₀ pi_pos).mp hh

end Curvature

end FengWangKac.Boltzmann
