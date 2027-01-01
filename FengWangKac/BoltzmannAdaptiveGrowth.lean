import FengWangKac.BoltzmannTraceLocalLogGlobal

/-! # Critical ball growth only above the current radius -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

structure Growth (f : Velocity → ℝ) (κ K r : ℝ) : Prop where
  density : Density f
  bound : 1 ≤ K
  ball : ∀ a ≥ r, ∀ x, (∫ v in closedBall x a, f v) ≤ K*a^κ

theorem Growth.pos (h : Growth f κ K r) : 0 < K := zero_lt_one.trans_le h.bound

theorem Growth.above (h : Growth f κ K r) (ha : r ≤ a) : Growth f κ K a :=
  ⟨h.density,h.bound,fun s hs => h.ball s (ha.trans hs)⟩

theorem Growth.cap (h : Growth f κ K r) (hr : 0 < r) (x : Velocity) :
    sample (CapMass.cap r) f x ≤ K*r^κ :=
  (CapMass.sample_ball h.density hr x).trans (h.ball r le_rfl x)

theorem Growth.watch (h : Growth f κ K r) (hr : 0 < r) (x : Velocity) (Q : ℝ) :
    Watch f x r 1 Q (K*r^κ) (K*r^κ) := by
  constructor
  · intro z _
    rw [one_mul]
    exact h.cap hr z
  · intro z
    rw [one_mul]
    exact h.cap hr z

theorem Growth.cubic (h : Growth f κ K r) (hr : 0 < r) (hu : κ ≤ 3)
    (x : Velocity) (a : ℝ) (ha : 1 ≤ a) :
    (∫ v in closedBall x (a*r), f v) ≤ 1*a^3*(K*r^κ) := by
  have ha' := zero_lt_one.trans_le ha
  have hK := h.pos
  refine (h.ball _ (le_mul_of_one_le_left hr.le ha) x).trans ?_
  rw [Real.mul_rpow ha'.le hr.le,← Real.rpow_natCast,one_mul,mul_left_comm K]
  push_cast
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha hu) (by positivity)

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
