import FengWangKac.BoltzmannLandingExterior

/-! # Localizing any large focused maximum inside the comparison ball -/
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

structure Fit (n : ℕ) (l D G ν₀ J Q A : ℝ) : Prop extends Scales n l G ν₀ J Q where
  power : 2 ≤ n
  width : 128 ≤ A
  outer : A ≤ J^3
  room : 4*Q ≤ A*J
  remote : 16 * (4*Q/(A*J))^(2*n) ≤ 1/J^2
  cheap : factor l D ν₀ J ≤ 1

theorem Fit.pos (h : Fit n l D G ν₀ J Q A) : 0 < J ∧ 0 < Q ∧ 1 ≤ A := by
  have h₁ := h.large
  have h₂ := h.focus
  exact ⟨by linarith,by linarith,by linarith [h.width]⟩

theorem Fit.radii (h : Fit n l D G ν₀ J Q A) (hr : 0 < r) (hR : R = A*(J*r)) :
    128*J*r ≤ R ∧ R ≤ J^4*r ∧ 4*(Q*r) ≤ R ∧ r ≤ R/4 := by
  obtain ⟨hj,hq,ha⟩ := h.pos
  have h₁ := mul_le_mul_of_nonneg_right h.width (mul_pos hj hr).le
  have h₂ := mul_le_mul_of_nonneg_right h.outer (mul_pos hj hr).le
  have h₃ := mul_le_mul_of_nonneg_right h.room hr.le
  have h₄ := mul_le_mul_of_nonneg_right h.large hr.le
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hr,h₁,h₂,h₃,h₄,hR]

theorem Fit.locate (h : Fit n l D G ν₀ J Q A) (hf : Density f)
    (hr : 0 < r) (hR : R = A*(J*r)) (hw : guard f y R ≤ M) (hM : 0 < M)
    (hX : Margin l D G ν₀ κ B X) (hz : X/J^2*M ≤ focused n (Q*r) r y f x) :
    Position x y J r R := by
  obtain ⟨h₁,h₂,_,h₄⟩ := h.radii hr hR
  refine ⟨h₁,h₂,?_⟩
  by_contra! hh
  have ht := off_center hf hr (mul_pos h.pos.2.1 hr) h₄ h.power hw hh.le
  rw [hR,show 4*(Q*r)/(A*(J*r)) = 4*Q/(A*J) by
    rw [← mul_assoc,← mul_assoc,mul_div_mul_right _ _ hr.ne']] at ht
  have hv := hz.trans (ht.trans (mul_le_mul_of_nonneg_right h.remote hM.le))
  have hj := h.pos.1
  have he := le_of_mul_le_mul_right hv hM
  exact (not_le_of_gt (show 1 < X by linarith [hX.base]))
    ((div_le_div_iff_of_pos_right (by positivity : 0 < J^2)).mp he)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
