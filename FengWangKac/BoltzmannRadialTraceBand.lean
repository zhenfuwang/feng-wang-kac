import FengWangKac.BoltzmannRadialTracePrices

/-! # Dependence on the relative velocity cutoff after summation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

def radialBill (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (S : Shell) :=
  ENNReal.ofReal ((S.2:ℝ)^γ) * Fisher.circle b (radialCost γ f S)

theorem priced (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : 0 < ε) (hn : 0 < n) (f : Velocity → ℝ) (A : ℝ) (S : Shell)
    (hs : (S.2:ℝ) ≤ R) :
    ENNReal.ofReal ((S.2:ℝ)^(-2:ℝ)) *
      (ENNReal.ofReal (Radial.weight ε) * (n * unitPrice b γ f S A l D n)) ≤
    ENNReal.ofReal (errorPrice b A ε n * R^2) * kineticBill f S +
    ENNReal.ofReal (defectPrice A ε l D n * R^(-γ)) * radialBill b γ f S := by
  let z := (S.2:ℝ)
  have hz : 0 < z := S.2.property
  have hr := hz.trans_le hs
  have hp := Radial.weight_pos he
  have hq := turn_nn b A
  have hx := error_nn he b A n
  have hy := defect_nn hb he A n
  have h₁ := ENNReal.ofReal_le_ofReal (price_one hz hs he hn b A)
  have h₂ := ENNReal.ofReal_le_ofReal (price_two hz hs he n hb hγ A)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity : 0 ≤ errorPrice b A ε n * R^2)] at h₁
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (sq_nonneg z),
    ENNReal.ofReal_mul (by positivity : 0 ≤ defectPrice A ε l D n * R^(-γ))] at h₂
  have h := add_le_add (mul_le_mul_right' h₁ (shellAction f S))
    (mul_le_mul_right' h₂ (Fisher.circle b (radialCost γ f S)))
  rw [kineticBill,radialBill,← mul_assoc (ENNReal.ofReal (errorPrice _ _ _ _ * _)),
    ← mul_assoc (ENNReal.ofReal (defectPrice _ _ _ _ _ * _))]
  refine le_trans (le_of_eq ?_) h
  unfold unitPrice radialPrice z
  ring

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
