import FengWangKac.BoltzmannLandingMajor
import FengWangKac.BoltzmannLandingMinor

/-! # Local damping for each distant partner with the coarse budget error separated -/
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

structure Scales (n : ℕ) (l G ν₀ J Q : ℝ) : Prop where
  large : 32 ≤ J
  focus : 8*J ≤ Q
  slope : ∃ C, Slope n C ∧ C*G*8^(1-ν₀)*(J/Q) ≤ damp l ν₀

structure Position (x y : Velocity) (J r R : ℝ) : Prop where
  width : 128*J*r ≤ R
  outer : R ≤ J^4*r
  center : ‖x-y‖ ≤ R/4

theorem Position.include (h : Position x y J r R) (h₁ : 0 < J) (hr : 0 < r) (ha : a ≤ 64*J*r) :
    closedBall x a ⊆ closedBall y R := by
  intro v hv
  rw [mem_closedBall,dist_eq_norm] at hv ⊢
  linarith only [norm_sub_le_norm_sub_add_norm_sub v x y,h.center,h.width,ha,hv,mul_pos h₁ hr]

def netCost (D G ν₀ : ℝ) := D*512 + frozenCost G ν₀

theorem Scales.partner (h : Scales n l G ν₀ J Q)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hf : Density f)
    (hr : 0 < r) (hp : Position x y J r R) (hx : Peak n (Q*r) r y f x)
    (hE : E = sample (CapMass.cap r) f x) (hM : M = mass f y R)
    (hd : J^4*r ≤ ‖x-w‖) (ht : Integrable fun v => tested b γ (CapMass.cap r) f x (v,w))
    (hi : Integrable fun v => bill b γ G ν₀ κ f y R (J*r) (v,w)) :
    (J*r)^ν₀*(f w * unrestricted b γ (CapMass.cap r) f x w) ≤
      (netCost D G ν₀/J^2*M - damp l ν₀*E)*(‖x-w‖^(γ+ν₀)*f w) +
      (J*r)^ν₀*factor l D ν₀ J * ∫ v, bill b γ G ν₀ κ f y R (J*r) (v,w) := by
  have hJ : 0 < J := by linarith [h.large]
  have h₁ (a : ℝ) (ha : a ≤ 64*J*r) : mass f x a ≤ M := by
    rw [hM]
    exact setIntegral_mono_set hf.integrable.integrableOn
      (ae_of_all _ hf.nonneg) (Eventually.of_forall (hp.include hJ hr ha))
  have h₂ := hp.width.trans (hp.outer.trans hd)
  have hv := remove hb hg hγ hk he hf hr h.large
    (by linarith only [hp.width,mul_pos hJ hr]) hp.center h₂ ht hi
    (h₁ _ (by linarith))
  obtain ⟨C,hs,hc⟩ := h.slope
  have hm := minor_bound hb hg hf hr h.large h.focus hs hx hE hc hd
    (h₁ _ (by linarith only [mul_pos hJ hr])) γ
  have hn : 0 ≤ M := hM.symm ▸ integral_nonneg hf.nonneg
  have hh := freeze_scale hr hJ hd hn (hf.nonneg w) (zero_le_one.trans hg.size) γ ν₀
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (J*r)^ν₀)).trans ?_
  rw [mul_add (f w),mul_add,mul_add]
  unfold netCost
  rw [add_div]
  linarith only [hh,hm]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
