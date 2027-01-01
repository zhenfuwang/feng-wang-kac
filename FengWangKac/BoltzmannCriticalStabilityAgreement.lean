import FengWangKac.BoltzmannSharpCoolingRate

/-! # Transferring pressure, local mass and occupied sets between representatives -/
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
namespace CriticalStability
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open Partial Partial.Smoothing
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}

theorem lighter (hr : 0 < r) (hf : Density f) (hn : n₀ ≤ n) (hε : ε ≤ ε₀)
    (h : Light f r κ ε n) : Light f r κ ε₀ n₀ := by
  intro x
  have h₁ : 0 ≤ sample (CapMass.cap r) f x :=
    integral_nonneg fun _ => mul_nonneg (CapMass.cap_mem _ _).1 (hf.nonneg _)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (le_add_of_nonneg_right (norm_nonneg x)) hn) h₁).trans
      ((h x).trans (mul_le_mul_of_nonneg_right hε (by positivity)))

theorem transfer_light (hfg : f =ᵐ[volume] g) (h : Light f r κ ε n) : Light g r κ ε n := by
  intro x
  have he : sample (CapMass.cap r) g x = sample (CapMass.cap r) f x := by
    apply integral_congr_ae
    filter_upwards [hfg] with v hv
    rw [hv]
  rw [he]
  exact h x

theorem transfer_pressure (hfg : f =ᵐ[volume] g) (h : AllCuts f κ B) : AllCuts g κ B := by
  intro r hr x
  have he : pressure g r κ x = pressure f r κ x := by
    apply integral_congr_ae
    filter_upwards [hfg] with v hv
    rw [Interior.cut,Interior.cut,hv]
  rw [he]
  exact h r hr x

theorem transfer_reserve (hfg : f =ᵐ[volume] g) (h : Reservoir f c₀) : Reservoir g c₀ := by
  intro x
  have he : good g c₀ x =ᵐ[volume] good f c₀ x := by
    filter_upwards [hfg] with v hv
    change (v ∈ good g c₀ x) = (v ∈ good f c₀ x)
    simp [good,hv]
  rw [measureReal_def,measure_congr he]
  exact h x

end CriticalStability
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
