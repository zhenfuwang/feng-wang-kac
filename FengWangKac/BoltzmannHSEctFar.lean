import FengWangKac.BoltzmannHSEctDrift

/-! # Zero-order damping at a localized velocity contact -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Kato
namespace InteriorTrace
open Frozen

variable {F₀ : Velocity → ℝ} {Q N₀ B₀ R₀' H₀ θ₀ ξ₀ ν V E E₀ F₁ G₀ U₀ : ℝ}
theorem far (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hu : ν₀ < 1) (hκ : 0 < κ) (hγ : VerySoft γ) (hf : Density f)
    (hp : Probe r ψ)
    (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z) (hX : X = 1+‖x‖)
    (hw : ∀ᵐ w ∂volume, ‖w‖ ≤ 10 → κ ≤ f w)
    (hc : Allowance ψ f x r A Q H E U)
    (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (hL : 16*A ≤ L) (hlr : 16*L*r ≤ 1)
    (hW : (∫ v in closedBall x (32*X*K*r), f v) ≤ 2*E)
    (hP : (∫ w in (closedBall x (L*r))ᶜ, ‖x-w‖^(γ+ν₀)*f w) ≤ P)
    (hi : Integrable (fun e : Event => product f f e.1 * move ψ x e.1 e.2) (full b γ).law) :
    r^ν₀ * (∫ e in {e : Event | L*r < ‖x-e.1.2‖},
      product f f e.1 * move ψ x e.1 e.2 ∂(full b γ).law) +
      (κ/8^3*negative l ν₀)/X^3 * K^(-ν₀) * Z ≤
      fee G A L Q H E U ν₀ * P + κ/8^3*G*blurCharge * K^(-3-ν₀) * (2*E) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hj := drift hb hg hu hκ hγ hf hp hZ hZ' hX hw hc hK hA hL hlr hP hi
  rw [rescale hX' hK hp.radius,← add_sub_assoc] at hj
  refine (le_sub_iff_add_le.mp hj).trans (add_le_add le_rfl ?_)
  have hg' := hg.size
  have hp' := blur_pos
  have h₁ := div_le_self (show 0 ≤ κ/8^3*G*blurCharge by positivity) (one_le_pow₀ hX' (n := 3))
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) hW
    (integral_nonneg hf.nonneg) (by positivity)

end InteriorTrace
end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
