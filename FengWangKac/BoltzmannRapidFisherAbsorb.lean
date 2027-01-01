import FengWangKac.BoltzmannRapidFisherScale

/-! # Absorption at the fractional diffusion scale -/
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

variable {D₀ : ℝ}

theorem rescale₂ (hν : 0 < ν₀) (ht : t ∈ Ioc (0:ℝ) 1)
    (hr : r ∈ Ioc (0:ℝ) (1/2)) (c₀ A₀ : ℝ) :
    ∃ ρ ∈ Ioc (0:ℝ) (1/2), ρ^ν₀ = r^ν₀*t ∧
      t^((2:ℝ)/ν₀)*(bill₂ c₀ A₀ / ρ^2) = (bill₂ c₀ A₀ / r^2) := by
  have ht' := ht.1
  have hr' := hr.1
  refine ⟨r*t^ν₀⁻¹,⟨by positivity,(mul_le_of_le_one_right hr'.le
    (Real.rpow_le_one ht'.le ht.2 (by positivity))).trans hr.2⟩,?_,?_⟩
  · rw [Real.mul_rpow hr'.le (by positivity),Real.rpow_inv_rpow ht'.le hν.ne']
  have hh : (t^ν₀⁻¹)^2 = t^((2:ℝ)/ν₀) := by
    rw [← Real.rpow_mul_natCast ht'.le]
    congr 1
    push_cast
    ring
  rw [mul_pow,hh]
  have hp : 0 < t^((2:ℝ)/ν₀) := by positivity
  field_simp

theorem absorb₂ (hν : 0 < ν₀) (ht : t ∈ Ioc (0:ℝ) 1)
    (hr : r ∈ Ioc (0:ℝ) (1/2)) (hD : 0 ≤ D₀)
    (hc : K*r^ν₀ ≤ 1/(4*(2/ν₀))) (hd : t*D₀ ≤ 2*(2/ν₀)*I)
    (h : ∀ ρ ∈ Ioc (0:ℝ) (1/2), I ≤ K*ρ^ν₀*D₀ + (bill₂ c₀ A₀ / ρ^2)*B) :
    t^((2:ℝ)/ν₀)*I ≤ 2*(bill₂ c₀ A₀ / r^2)*B := by
  obtain ⟨ρ,hρ,he,hh⟩ := rescale₂ hν ht hr c₀ A₀
  have h₁ : K*ρ^ν₀*D₀ ≤ I/2 := by
    rw [he,← mul_assoc,mul_assoc]
    refine (mul_le_mul_of_nonneg_right hc (mul_nonneg ht.1.le hD)).trans ?_
    have hp : 0 < 2/ν₀ := by positivity
    rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 4*(2/ν₀))]
    linarith only [hd]
  have ht' := ht.1
  have h₂ := mul_le_mul_of_nonneg_left (show I ≤ 2*(bill₂ c₀ A₀ / ρ^2)*B by
    linarith only [h ρ hρ,h₁]) (by positivity : 0 ≤ t^(2/ν₀))
  linarith only [h₂,congrArg (fun x => x*B) hh]

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
