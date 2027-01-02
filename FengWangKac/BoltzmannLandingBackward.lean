import FengWangKac.BoltzmannLandingBackStep

/-! # All larger radii obey the same backward bound on an intrinsic time interval -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

theorem backward (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hm : ∀ t ∈ Icc s T, Mass (u t) κ K) (hs : 0 ≤ s) (ht : s ≤ T)
    (hR : 0 < R) (hp : ∀ z ∈ Icc s T, 1+pressure (u z) R κ y ≤ P)
    (hδ : coefficient γ G ν₀ κ K*P/R^ν₀*(T-s) ≤ 1/64) :
    ∀ t ∈ Icc s T, guard (u t) y R ≤ 64 * guard (u T) y R := by
  let M := record u y s T R
  have hf := (hm T (right_mem_Icc.mpr ht)).density
  have hM : 0 ≤ M := (guard_nn hf hR y).trans (to_record hm hR (right_mem_Icc.mpr ht) y)
  have h₀ : M ≤ 32*guard (u T) y R + M/2 := by
    refine record_upper (fun t ht' => ?_) ht
    refine csSup_le (values_nonempty _ _ _) ?_
    rintro _ ⟨ρ,hρ,rfl⟩
    have hρ₀ := hR.trans_le hρ
    have hρ' : R ≤ 2*ρ := by linarith
    have hh := back_step hl hb hg hk he hν hm hs ht' hR hρ' (show M = _ from rfl) hp
    have h₁ := (mass_sample (hm _ ht').density hρ₀ y).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))
    have h₃ := (sample_ball hf (by positivity : 0 < 2*ρ) y).trans
      (mass_guard hf hR hρ' y)
    have h₄ := mul_le_mul_of_nonneg_right hδ hM
    have he₀ : (R/ρ)^4 * (coefficient γ G ν₀ κ K*P/R^ν₀ * ((2*ρ/R)^4*M) * (T-s)) =
        16 * (coefficient γ G ν₀ κ K*P/R^ν₀*(T-s)*M) := by field_simp; ring
    have hv : (R/ρ)^4*sample (CapMass.cap (2*ρ)) (u T) y ≤ 16*guard (u T) y R := by
      refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (R/ρ)^4)).trans_eq (by field_simp; ring)
    linarith only [he₀,hv,h₄,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (R/ρ)^4 by positivity)]
  exact fun t ht' => (to_record hm hR ht' y).trans (by change M ≤ _; linarith only [h₀])

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
