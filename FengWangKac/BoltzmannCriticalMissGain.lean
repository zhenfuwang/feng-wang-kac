import FengWangKac.BoltzmannCriticalMissEdge
import FengWangKac.BoltzmannMixedWindowWeak

/-! # Unweighted weak tails at all intermediate critical exponents -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

theorem scale (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hX : 0 < X) (hM : 0 < M)
    (hR : R = frequency γ P X M) :
    R^q₁ * X^(1-q₁*index γ)*M^(1-p₁) = X*M^(1-P) := by
  have h := MixedWindow.convert_scale hP he hscale hX hM
    (show X = X*M^(P-P) by rw [sub_self,Real.rpow_zero,mul_one]) hR
  rw [← h,mul_comm (M^(p₁-1)),mul_assoc,← Real.rpow_add hM]
  ring_nf
  simp

theorem gain (hf : Density f) (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3)
    (hX : 0 < X) (hM : 0 < M) (hR : R = frequency γ P X M)
    (hK : K ≤ threshold p₁ * X^(1-q₁*index γ))
    (h : X*M^(1-P)/2 < tail (M/2) f) :
    ∃ L ≥ M/2, K*R^q₁ < L^p₁ * volume.real {v | L < f v} := by
  have hr : 0 < R := hR.symm ▸ frequency_pos hX hM _ _
  have ht := threshold_pos p₁
  by_contra! hn
  have hw : HighTail.Weak f p₁ (M/2) (threshold p₁ * (R^q₁*X^(1-q₁*index γ))) := by
    intro L hL
    rw [HighTail.size_volume hf]
    exact (hn _ hL).trans ((mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hr.le q₁)).trans_eq
      (by ring))
  have h₀ := BalanceTail.integrate hf (half_pos hM) hp (by positivity) hw
  rw [previous hM,← mul_assoc 2 (threshold p₁),mul_assoc (2*threshold p₁)
    (R^q₁*X^(1-q₁*index γ)),scale hP he hscale hX hM hR] at h₀
  apply h.not_ge
  apply h₀.trans_eq
  unfold threshold
  field_simp

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
