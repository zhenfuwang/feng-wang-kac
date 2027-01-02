import FengWangKac.BoltzmannTransverseDecayPartner

/-! # Absorption of the angular cost at the common velocity scale -/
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

theorem transfer (hM : 1 ≤ M) (hK : 1 ≤ K) (hr : 0 < r) (hX : 1 ≤ X)
    (hl : 0 < l) (hν : 0 < ν₀) (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hG : 1 ≤ G)
    (h : M^ν₀ * Q ≤ G*blurCharge) :
    (M^3)⁻¹/(8*X)^3*r^ν₀ * ((K/M*r)^(-ν₀) *
        (Q/K^3 * E - bandFloor l ν₀/4 * Z)) ≤
      (M^3)⁻¹/8^3*G*blurCharge * K^(-3-ν₀) * (2*E) -
        ((M^3)⁻¹/8^3 * negative (Diffuse.fraction (1/4) l/2) ν₀)/X^3 * K^(-ν₀)*Z := by
  have hp := blur_pos
  have hk := zero_lt_one.trans_le hK
  have hm := zero_lt_one.trans_le hM
  have hh : negative (Diffuse.fraction (1/4) l/2) ν₀ =
      negative (Diffuse.fraction (1/4) l) ν₀ / 2 := by unfold negative bandFloor; ring
  have he : (K/M*r)^(-ν₀) = (K*r)^(-ν₀)*M^ν₀ := by
    rw [div_mul_eq_mul_div,Real.div_rpow (by positivity) hm.le,Real.rpow_neg hm.le,div_inv_eq_mul]
  have hd : negative (Diffuse.fraction (1/4) l) ν₀ / 2 ≤ M^ν₀*(bandFloor l ν₀/4) :=
    (Diffuse.fraction_bound (1/4) l ν₀).trans (by
      rw [one_div,inv_mul_eq_div]
      exact le_mul_of_one_le_left (by have := bandFloor_pos hl ν₀; positivity)
        (one_le_rpow hM hν.le))
  rw [he,hh]
  refine (le_trans ?_ (sub_le_sub
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity : 0 ≤ (M^3)⁻¹/8^3*G*blurCharge)
        (one_le_pow₀ hX (n := 3))) (by positivity)) (by positivity)) le_rfl))
  rw [← rescale_portion hX hK hr]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_assoc ((K*r)^(-ν₀)),mul_sub (M^ν₀),mul_sub]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    h (by positivity : 0 ≤ (K*r)^(-ν₀))) (by positivity : 0 ≤ E/K^3)
  have h₂ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (K*r)^(-ν₀)*Z)
  refine sub_le_sub ?_ (by linarith only [h₂])
  have h₃ : 0 ≤ G*blurCharge*((K*r)^(-ν₀))*(E/K^3) := by positivity
  refine le_trans (le_of_eq ?_) (h₁.trans ?_)
  · ring
  convert le_add_of_nonneg_right (a := G*blurCharge*((K*r)^(-ν₀))*(E/K^3)) h₃ using 1
  ring

end TransverseDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
