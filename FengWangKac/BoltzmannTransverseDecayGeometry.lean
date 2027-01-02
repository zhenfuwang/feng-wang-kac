import FengWangKac.BoltzmannTransverseMassCharge
import FengWangKac.BoltzmannFarDecayCoercive
import FengWangKac.BoltzmannDiffuseDamping
import FengWangKac.BoltzmannRibbonPatchReturn

/-! # Velocity dependent geometry of the grazing band -/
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
namespace TransverseDecay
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
open RibbonPatch (plate packet_bound)
open CriticalBand (packet sample_packet)

theorem windows (hM : 1 ≤ M) (hX : 1 ≤ X) (hK : M^2 ≤ K)
    (hlo : X/M ≤ d) (hhi : d ≤ M*X) :
    X*K/M^2 ≤ K/M*d ∧ 1 ≤ K/M*d ∧ K/M*d ≤ X*K := by
  have hm := zero_lt_one.trans_le hM
  have hk := (one_le_pow₀ hM (n := 2)).trans hK
  have h₁ : X*K/M^2 ≤ K/M*d := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlo
      (by positivity : 0 ≤ K/M))
    field_simp
  refine ⟨h₁,le_trans ?_ h₁,?_⟩
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact hK.trans (le_mul_of_one_le_left (by positivity) hX)
  refine (mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ K/M)).trans_eq ?_
  field_simp

theorem angular_price (hM : 1 ≤ M) (hX : 1 ≤ X) (hK : 1 ≤ K)
    (hj : X*K/M^2 ≤ J) (hD : 0 < D) :
    D*512/J^2 ≤ Transverse.factor D M/(X*K)^2 := by
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ D*512) (by positivity)
    (pow_le_pow_left₀ (by positivity) hj 2)).trans_eq ?_
  unfold Transverse.factor
  field_simp

theorem partner_weight (hγ : VerySoft γ) (hM : 1 ≤ M) (hX : 1 ≤ X)
    (hd : 0 < d) (hhi : d ≤ M*X) (hg : 0 ≤ Z) (h : Z ≤ F) :
    ((M^3)⁻¹/(8*X)^3)*Z ≤ F*d^γ := by
  have hu := one_le_mul_of_one_le_of_one_le hM hX
  have h₁ := Real.rpow_le_rpow_of_nonpos hd hhi (hγ.2.trans (by norm_num : (-2:ℝ) ≤ 0))
  have h₂ := Real.rpow_le_rpow_of_exponent_le hu hγ.1.le
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat] at h₂
  rw [mul_comm]
  refine mul_le_mul h (le_trans ?_ (h₂.trans h₁)) (by positivity) (hg.trans h)
  field_simp
  norm_num

end TransverseDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
