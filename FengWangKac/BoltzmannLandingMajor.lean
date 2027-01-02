import FengWangKac.BoltzmannLandingTransfer

/-! # Removing all deflections above the local cutoff at the cost of the coarse gain -/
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

theorem remove (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hf : Density f)
    (hr : 0 < r) (hj : 32 ≤ J) (hu : 16*J*r ≤ R)
    (hx : ‖x-y‖ ≤ R/4) (hd : 128*J*r ≤ ‖x-w‖)
    (ht : Integrable fun v => tested b γ (CapMass.cap r) f x (v,w))
    (hi : Integrable fun v => bill b γ G ν₀ κ f y R (J*r) (v,w))
    (hm : mass f x (8*(8*J)*r) ≤ Z) :
    f w * unrestricted b γ (CapMass.cap r) f x w ≤
      f w * (grazing b γ (8*J*r/‖x-w‖) (CapMass.cap r) f x w +
        Z * (11264*(8*J)*‖x-w‖^γ) * (G*(8*J*r/‖x-w‖)^(1-ν₀))) +
      factor l D ν₀ J * ∫ v, bill b γ G ν₀ κ f y R (J*r) (v,w) := by
  have hf' := Frozen.freeze hg hf (probe_cap hr)
    (show γ ∈ Icc (-3:ℝ) 0 from ⟨hγ.1.le,by linarith [hγ.2]⟩)
    (by linarith : 1 ≤ 8*J) (by linarith : 16*(8*J)*r ≤ ‖x-w‖) hm
  let s := 8*J*r/‖x-w‖
  have h₁ := sub_le_iff_le_add'.mp hf'.2
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ (hf.nonneg w)) le_rfl)
  have heq : f w * unrestricted b γ (CapMass.cap r) f x w =
      ∫ v, tested b γ (CapMass.cap r) f x (v,w) := by
    rw [unrestricted,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun v => by simp only [tested,product]; ring)
  rw [heq,← integral_const_mul,← integral_const_mul,
    ← integral_add (hf'.1.const_mul _) (hi.const_mul _)]
  refine integral_mono ht ((hf'.1.const_mul _).add (hi.const_mul _)) (fun v => ?_)
  have hd' : 2*r ≤ ‖x-w‖ := by linarith only [hd,hr,mul_le_mul_of_nonneg_right hj hr.le]
  have hv := transfer hb hg hγ hk he hf hr hj hu hx hd' v
  simp only [tested,split_effect hg (probe_cap hr) γ s,product]
  rw [product] at hv
  unfold s
  linarith only [hv]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
