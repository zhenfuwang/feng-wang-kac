import FengWangKac.BoltzmannRapidFisherEnvelope

/-! # A polynomially weighted Fisher inequality at the inverse square scale -/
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

def order (j n : ℕ) := momentIndex (2*(j+1)) n * 4

theorem order_pos (j n : ℕ) : 0 < order j n :=
  Nat.mul_pos (momentIndex_pos _ _) (by decide)

def cost (c₀ A₀ ρ : ℝ) := bill₂ c₀ A₀ / ρ^2

theorem cost_nn (c₀ A₀ ρ : ℝ) : 0 ≤ cost c₀ A₀ ρ :=
  div_nonneg (bill₂_nn _ _) (by positivity)

theorem weighted_local (j : ℕ) (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hρ : ρ ∈ Ioc (0:ℝ) (1/2)) (hn : 1 ≤ n)
    (hk : ((2*(j+1)+3 : ℕ):ℝ) ≤ (n:ℝ)*ν₀)
    (hm : Relaxation.moment (order j n) f ≤ B) (hf₃ : Expected volume (fun x => f x^3) B) :
    PowerWeight.info j f ≤ UniformScore.factor c₀ A₀ l ν₀ * 2^3 * ρ^ν₀ * Center.diss b γ f +
      cost c₀ A₀ ρ * amount B := by
  obtain ⟨hi,he,hj⟩ := decomposition hf hb.folded hγ
  have hw := (envelope_total hf (momentIndex_pos (2*(j+1)) n) hm hf₃ ρ).scale (cost_nn c₀ A₀ ρ)
  rw [PowerWeight.info,← he,← integral_const_mul,← integral_const_mul]
  refine le_trans ?_ (add_le_add le_rfl hw.le)
  rw [← integral_add (hi.const_mul _) hw.integrable]
  refine integral_mono_ae ((PowerWeight.weighted_energy_int j hf).const_mul _)
    ((hi.const_mul _).add hw.integrable) ?_
  filter_upwards [hj] with x hx
  refine le_trans (le_of_eq ?_) ((scaled_local hf hc ha hl hγ hb hρ hn hk hx).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (majorant hf _ _ x) (cost_nn _ _ _))))
  rw [PowerWeight.weight_bracket,amplitude_energy hf,Fisher.score_norm]
  ring

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
