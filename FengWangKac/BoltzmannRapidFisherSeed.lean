import FengWangKac.BoltzmannRapidFisherBound

/-! # The signed lower bound with the translated local mass -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RapidFisher
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}
open UniformScore
variable {X₁ S₀ X₂ Y₀ : ℝ}

def gain (B z : ℝ) := Spatial.core/2 * z^2 - (18/Spatial.core) * B^2

theorem seed_improved (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hX : 1 ≤ X) (hx : 1+‖x‖ ≤ 2*X) (hn : 1 ≤ n)
    (hρ : ρ ∈ Ioc (0:ℝ) (1/2)) (hr : r = ρ/X^n) (hs : s ∈ Continuation.band r) :
    gain (legPrice c₀ A₀ X ρ (scale ρ f x) n) ‖logGradient f x‖ ≤ ∫ J, seed f x s J ∂spinLaw 0 := by
  subst r
  obtain ⟨h₁',h₂',h₃'⟩ := allowed hX hn hρ hs
  obtain ⟨_,hR,ht,hu⟩ := band_scales (UniformScore.radius hρ hX n) hs
  let ξ := logGradient f x
  have h₀ := (abs_le.mp (signed hf hc ha hl hρ.1 (t := -1) (by simpa using hR)
    (by simp) hX hx h₁' ξ 0)).1
  have h₁ := (abs_le.mp (signed hf hc ha hl hρ.1 ht (abs_sin_le_one _) hX hx h₂' ξ (s/2+π/2))).2
  have h₂ := (abs_le.mp (signed hf hc ha hl hρ.1 hu (by rw [abs_neg]; exact abs_cos_le_one _)
    hX hx h₃' ξ (s/2))).2
  have h₃ : gain (legPrice c₀ A₀ X ρ (scale ρ f x) n) ‖ξ‖ ≤ Spatial.core * ‖ξ‖^2 - 6*‖ξ‖*legPrice c₀ A₀ X ρ (scale ρ f x) n := by
    have h := core_pos
    unfold gain
    field_simp
    linarith only [sq_nonneg (Spatial.core*‖ξ‖-6*legPrice c₀ A₀ X ρ (scale ρ f x) n)]
  have hA := (spot_spin x).mul_const (‖ξ‖^2)
  have hB := (leg_integrable hf x ξ (-1) 0).const_mul 2
  have hC := (leg_integrable hf x ξ (sin (s/2)) (s/2+π/2)).const_mul 2
  have hD := (leg_integrable hf x ξ (-cos (s/2)) (s/2)).const_mul 2
  unfold seed
  rw [integral_sub ((hA.add'' hB).sub' hC) hD,integral_sub (hA.add'' hB) hC,
    integral_add hA hB,integral_mul_const,spot_total]
  simp only [integral_const_mul]
  dsimp only [ξ] at h₀ h₁ h₂ h₃
  linarith only [h₀,h₁,h₂,h₃]

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
