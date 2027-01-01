import FengWangKac.BoltzmannRapidFisherScale

/-! # An integrable error controlled by a polynomial moment and the cubic norm -/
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

theorem product_bound (ha : 1 ≤ X) (hf : 0 ≤ E) (hs : 1 ≤ Z) (he : Z^4 = 1+G) :
    X*E*Z^2 ≤ 2*X^4*E + E^3 + G := by
  have hx : X ≤ X^4 := by simpa using pow_le_pow_right₀ ha (show 1 ≤ 4 by decide)
  have hz := one_le_pow₀ hs (n := 2)
  have hu : (Z^2-1)^2 ≤ G := by linarith only [he,hz]
  have hp : (X*E)^2 ≤ X^4*E + E^3 := by
    linarith only [mul_nonneg hf (sq_nonneg (X^2-E)),sq_nonneg (X*E)]
  linarith only [hu,hp,mul_le_mul_of_nonneg_right hx hf,sq_nonneg (X*E-(Z^2-1)),
    sq_nonneg (X*E),sq_nonneg (Z^2-1)]

def amount (B : ℝ) := 3*B+unitVolume

theorem amount_pos (hB : 0 < B) : 0 < amount B :=
  add_pos (by positivity) unitVolume_pos

def envelope (k : ℕ) (ρ : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  2*Relaxation.weight (k*4) f x + (f x)^3 + average ρ f x

theorem majorant (hf : LogSlice f c C a A L) (k : ℕ) (ρ : ℝ) (x : Velocity) :
    bracket x^k * f x * scale ρ f x^2 ≤ envelope k ρ f x := by
  have h := product_bound (one_le_pow₀ (bracket_ge_one x) (n := k)) (hf.density.pos x).le
    (scale_one hf.density ρ x) (fourth hf.density ρ x)
  unfold envelope Relaxation.weight
  rw [pow_mul]
  exact h.trans_eq (by ring)

theorem envelope_total (hf : LogSlice f c C a A L) (hk : 0 < k)
    (hm : Relaxation.moment (k*4) f ≤ B) (hf₃ : Expected volume (fun x => f x^3) B) (ρ : ℝ) :
    Expected volume (envelope k ρ f) (amount B) := by
  have hw : Expected volume (Relaxation.weight (k*4) f) B :=
    ⟨Relaxation.weight_int hf (by omega),hm⟩
  exact (((hw.scale zero_le_two).add hf₃).add (average_total hf ρ)).trans (by unfold amount; linarith)

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
