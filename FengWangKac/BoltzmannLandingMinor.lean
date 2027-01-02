import FengWangKac.BoltzmannLandingScale
import FengWangKac.BoltzmannLandingRibbon

/-! # Damping by small deflections at a weighted maximum -/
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

def damp (l ν₀ : ℝ) := bandFloor l ν₀ / 2

theorem damp_pos (hl : 0 < l) (ν₀ : ℝ) : 0 < damp l ν₀ :=
  half_pos (bandFloor_pos hl ν₀)

theorem minor_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Density f) (hr : 0 < r) (hj : 32 ≤ J) (hq : 8*J ≤ Q)
    (hs : Slope n C) (hx : Peak n (Q*r) r y f x) (hE : E = sample (CapMass.cap r) f x)
    (hc : C*G*8^(1-ν₀)*(J/Q) ≤ damp l ν₀)
    (hd : J^4*r ≤ ‖x-w‖) (hm : mass f x (2*J*r) ≤ M) (γ : ℝ) :
    (J*r)^ν₀*(f w * grazing b γ (8*J*r/‖x-w‖) (CapMass.cap r) f x w) ≤
      (D*512/J^2*M - damp l ν₀*E)*(‖x-w‖^(γ+ν₀)*f w) := by
  have hJ : 0 < J := by linarith
  have hQ : 0 < Q := by linarith
  have h₀ : J^2*r ≤ ‖x-w‖ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ J) (by decide : 2 ≤ 4)) hr.le).trans hd
  have hd' : 0 < ‖x-w‖ := lt_of_lt_of_le (by positivity) hd
  have hu : 2*(J*r/‖x-w‖) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hd',one_mul]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : 2*J ≤ J^2) hr.le).trans h₀
  have h₁ := net hb hg hf (by linarith : 1 ≤ J) hr hd' h₀ rfl hu hm hE
  have hC := zero_lt_one.trans_le hs.size
  have hE' : 0 ≤ E := hE.symm ▸ CapMass.cap_nonneg hf r x
  have h₂ := hx.shift hf hr hQ hs hE.ge
  have h₃ : ‖x-w‖*(8*J*r/‖x-w‖) ≤ Q*r := by
    rw [mul_div_cancel₀ _ hd'.ne']
    exact mul_le_mul_of_nonneg_right hq hr.le
  have h₄ : 2*(J*r/‖x-w‖) ≤ 8*J*r/‖x-w‖ := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [mul_pos hJ hr]) hd'.le
  have hw := hf.nonneg w
  have hf₀ : 0 ≤ f w * ‖x-w‖^γ := by positivity
  have hh := reserved hg hf (probe_cap hr) h₂ (by positivity) hQ (by positivity : 0 < J*r/‖x-w‖)
    (by positivity) h₃ hf₀ le_rfl (.inr h₄)
  refine (mul_le_mul_of_nonneg_left (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₁ hf₀))) (by positivity : 0 ≤ (J*r)^ν₀)).trans ?_
  rw [mul_add,tilt_scale hr hJ hd' hQ]
  have ht := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ E*(‖x-w‖^(γ+ν₀)*f w))
  have hv := congrArg (fun z => z * (f w * (D*512/J^2*M - bandFloor l ν₀*E)))
    (unit_scale (mul_pos hJ hr) hd' γ ν₀)
  dsimp only at hv
  unfold damp at *
  linarith only [ht,hv]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
