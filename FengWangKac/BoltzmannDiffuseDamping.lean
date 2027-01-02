import FengWangKac.BoltzmannDiffuseAway
import FengWangKac.BoltzmannDiffuseScales

/-! # Damping at all sufficiently fine spatial and angular scales -/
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
namespace Diffuse
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}

/-- Enlarging the velocity cutoff by a factor M and dividing the angular
aperture by M leaves the sampled velocity ball unchanged. -/
theorem damping (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hc : 0 < c₀) (hδ : 0 < δ) (hM : 1 ≤ M) (hw : Patch f M c₀ δ ρ)
    (hk : M ≤ K) (hρ : L*r ≤ ρ) :
    Damping b γ ν₀ (cost G M ν₀) (fraction δ l) c₀ f K L r := by
  intro ψ Z X κ α J Z₁ C E U B x hγ hf hp hZ hZ' hX
    he hk' ha hi hC hu' hK hJ hz hz' hlr hW hB hP hl hint
  have hM' := zero_lt_one.trans_le hM
  have hK' := zero_lt_one.trans_le hK
  have h₁ : 1 ≤ K/M := (one_le_div hM').mpr hk
  have h₂ (a : ℝ) : a*(M*X)*(K/M) = a*X*K := by field_simp
  have h₃ := away_patch hb (increased hg hb.exponent.1 hM) hg hν hc hγ hf hp hZ hZ' hX
    hM hw hρ (fraction_bound δ l ν₀) he hk' ha hi hC hu' h₁ (by rw [h₂]; exact hJ)
    hz hz' hlr (by rw [h₂]; exact hW) hB hP hl hint
  rw [rescale hM hk] at h₃
  have h₄ := negative_pos (half_pos (fraction_pos hδ
    hb.lower_pos)) ν₀
  have hX' : 0 < X := by rw [hX]; positivity
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le h₁)
      (div_le_self hK'.le hM) (neg_nonpos.mpr hb.exponent.1.le)) (by positivity)) hZ')) h₃

end Diffuse
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
