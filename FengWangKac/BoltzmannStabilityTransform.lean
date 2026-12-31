import FengWangKac.BoltzmannCriticalBarrier

/-! # A bounded increasing transform for quadratic growth at a maximum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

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
namespace Stability

variable {γ₀ γ₁ γ₂ : ℝ}

def damp (δ x : ℝ) := x / (1 + δ*x)

theorem damp_le (hδ : 0 ≤ δ) (hx : 0 ≤ X) : damp δ X ≤ X :=
  div_le_self hx (by simpa using mul_nonneg hδ hx)

theorem damp_nonneg (hδ : 0 ≤ δ) (hx : 0 ≤ X) : 0 ≤ damp δ X :=
  div_nonneg hx (by positivity)

theorem damp_mono (hδ : 0 ≤ δ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : damp δ X ≤ damp δ Y) : X ≤ Y := by
  unfold damp at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  linarith only [h]

theorem undo (hδ : 0 ≤ δ) (hx : 0 ≤ X) (hu : δ*U ≤ 1/2)
    (h : damp δ X ≤ U) : X ≤ 2*U := by
  rw [damp,div_le_iff₀ (by positivity)] at h
  linarith only [h,mul_le_mul_of_nonneg_right hu hx]

theorem damp_deriv (hδ : 0 ≤ δ) (hx : 0 ≤ H t)
    (hd : HasDerivWithinAt H d (Icc 0 T) t) :
    HasDerivWithinAt (fun y => damp δ (H y)) (d/(1 + δ*H t)^2) (Icc 0 T) t := by
  convert hd.div ((hd.const_mul δ).const_add 1) (show 1 + δ*H t ≠ 0 by positivity) using 1
  ring

theorem damp_rate (hδ : 0 ≤ δ) (hx : 0 ≤ X) (hd : d < K * X * (1+δ*X)) :
    d/(1+δ*X)^2 < K * damp δ X := by
  unfold damp
  rw [div_lt_iff₀ (by positivity)]
  exact hd.trans_eq (by field_simp)

end Stability
end Continuation
end FengWangKac.Boltzmann
