import FengWangKac.BoltzmannLandingPaymentFar

/-! # A differential inequality with a fixed coarse cap subtracted from the local peak -/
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

def velocity (l ν₀ P J r : ℝ) := damp l ν₀/4*P/(J*r)^ν₀

theorem Scales.damping (h : Scales n l G ν₀ J Q)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hm : Mass f κ K) (hr : 0 < r) (hA : 1 ≤ A) (hR : R = A*(J*r))
    (hp : Position x y J r R) (hx : Peak n (Q*r) r y f x)
    (hP : High γ G ν₀ κ K J A P) (hu : pressure f R κ y ≤ B*P)
    (hU : P ≤ ∫ w, outer f x κ (J^4*r) w)
    (hw : guard f y R ≤ M) (hB : 1 ≤ B)
    (hX : Margin l D G ν₀ κ B X)
    (hz : X/J^2*M ≤ focused n (Q*r) r y f x)
    (hi : Integrable (test f x r) (full b γ).law)
    (ht : Integrable (test f y R) (full b γ).law) :
    shade n (Q*r) y x * CapMass.motion b γ f x r -
        factor l D ν₀ J * CapMass.motion b γ f y R +
      velocity l ν₀ P J r * focused n (Q*r) r y f x ≤ 0 := by
  have hJ : 0 < J := by linarith [h.large]
  have hQ : 0 < Q := by linarith [h.focus]
  have ha := mul_pos hQ hr
  have hR₀ : 0 < R := by rw [hR]; positivity
  have hM := (guard_nn hm.density hR₀ y).trans hw
  have h₁ := near_payment hg hγ he hν hm hr (by linarith [h.large] : 1 ≤ J) hi hp hP hw
  have h₂ := h.far hb hg hγ hk he hν hm hr hp hx rfl rfl hi ht
  have h₃ := major_payment hb hg hγ hk he hν hm hr hJ hA hR hP hu hw hB ht _ n ha x
  have h₄ := far_payment hb.lower_pos hb.upper_pos hg.size hJ hM
    (inner_mass hm.density hR₀ hw) (CapMass.cap_nonneg hm.density r x)
    (shade_pos ha n x y) (shade_le ha n x y) hP.pos hU hX hz
  have h₅ := (mul_le_mul_of_nonneg_left h₁ (shade_pos ha n x y).le).trans
    (mul_le_of_le_one_left (mul_nonneg (div_nonneg hP.pos.le (sq_nonneg _)) hM)
      (shade_le ha n x y))
  rw [split_motion hi (J^4),velocity,focused]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (J*r)^ν₀)
  rw [mul_zero,mul_add,← mul_assoc _ (_ / _),mul_div_cancel₀ _ (by positivity)]
  linarith only [h₃,h₄,h₅,mul_le_mul_of_nonneg_left h₂ (shade_pos ha n x y).le]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
