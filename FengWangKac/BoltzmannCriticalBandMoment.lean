import FengWangKac.BoltzmannCriticalBandPolynomial
import FengWangKac.BoltzmannWindowMassGlobal

/-! # A moment estimate on the unit neighborhood of a remote center -/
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

theorem moment (hf : Density f) (hr : r ∈ Ioc (0:ℝ) 1)
    (hm : Expected volume (Relaxation.weight n f) B)
    (hx : ‖x-y‖ ≤ 1) (hρ : 0 < ρ) (hy : bracket y = ρ^(-θ)) :
    sample (CapMass.cap r) f x ≤ (2^n*(2^n*B))*ρ^(θ*(n:ℝ)) := by
  have hh : bracket y ≤ 2*bracket x := by
    linarith only [bracket_le_dist_add y x,bracket_ge_one x,hx,norm_sub_rev y x]
  have hb := WindowMass.moment_ball hf hr hm x
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos y).le hh n)
    (show 0 ≤ ∫ v in closedBall x r, f v by exact integral_nonneg hf.nonneg)
  rw [mul_pow,mul_assoc] at hc
  have h := hc.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [hy,← Real.rpow_mul_natCast hρ.le,neg_mul,Real.rpow_neg hρ.le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hρ _),mul_comm] at h
  exact (CapMass.sample_ball hf hr.1 x).trans h

def Base (f : Velocity → ℝ) (κ ε r₀ : ℝ) (y : Velocity) :=
  ∀ x, ‖x-y‖ ≤ 1 → ∀ r ∈ Icc r₀ (1:ℝ), sample (CapMass.cap r) f x ≤ ε*r^κ

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
