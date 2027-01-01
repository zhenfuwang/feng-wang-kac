import FengWangKac.BoltzmannAdaptiveFrozen

/-! # Decay in the distance from a moving cap to each exterior partner -/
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

theorem exterior_partner (hg : Charges b ν₀ G) (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hγ : VerySoft γ)
    (he : κ = -(γ+ν₀)) (hc : Growth f κ K r) (hr : 0 < r) (hu : κ ≤ 3) (hQ : 4096 ≤ Q)
    (hx : Peak n (Q*r) r y f x) (hs : Slope n C) (hd : 256*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ (CapMass.cap r) f x w) ≤
      price G C * (K*r^κ) * (r^(saving ν₀)*(‖x-w‖^(γ+ν₀-saving ν₀)*f w) +
        Q^(-saving ν₀)*(‖x-w‖^(γ+ν₀)*f w)) := by
  let L := ‖x-w‖/r
  let A := aperture L Q
  have hL : 256 ≤ L := (le_div_iff₀ hr).mpr hd
  have hq : 256 ≤ Q := by linarith
  have hq' : 0 < Q := by linarith
  have hA : 2 ≤ A := le_min (aperture_low hL) (aperture_low hq)
  have h₁ : A ≤ Q := by
    refine (min_le_right _ _).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Q)
      (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have h₂ : L*r ≤ ‖x-w‖ := (div_mul_cancel₀ _ hr.ne').le
  have hf := hc.density
  have hh := frozen hg hν.1 hγ hf hr hc hu hq' hx hs h₁ hA (aperture_le hL Q) h₂
  have hk := hc.pos
  have hd' := (show 0 < 256*r by positivity).trans_le hd
  have hf' := hf.nonneg w
  refine hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (charge hg.size hs.size hL hq hν) (by positivity)) (by positivity)).trans_eq ?_)
  have h := scaling hd' hr (saving ν₀) κ Q
  rw [show -κ = γ+ν₀ by linarith,show -(κ+saving ν₀) = γ+ν₀-saving ν₀ by linarith] at h
  unfold L
  linarith only [congrArg (fun z => z*(price G C*(K*r^κ)*f w)) h]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
