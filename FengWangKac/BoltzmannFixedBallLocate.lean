import FengWangKac.BoltzmannFixedBallScale

/-! # A high localized maximum gives mass in a ball with a prescribed center -/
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
namespace FixedBall
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)
open MassWindows
open CriticalBand.Adaptive (Growth)
open LocalFisher LossWindow Appendix.Regularized

def reach : ℝ := 2097153

theorem reach_big : 1 ≤ reach := by norm_num [reach]

theorem capture (hr : 0 < r) (hK : 1 ≤ K) (hm : Adaptive.Growth f κ (1024*K) r)
    (h : K*r^κ/4 < maximum 3 (512*r) r y f) :
    K*r^κ/4 < ∫ v in closedBall y (reach*r), f v := by
  have ha : 0 < 512*r := by positivity
  obtain ⟨x,hx⟩ := peak_exists hm.density ha hr (by norm_num : 1 ≤ 3) y
  rw [hx.eq,focused] at h
  have hz := shade_pos ha 3 x y
  have hb := h.trans_le (mul_le_mul_of_nonneg_left (hm.cap hr x) hz.le)
  have hs : 1/4096 < shade 3 (512*r) y x :=
    lt_of_mul_lt_mul_right (by linarith only [hb] :
      1/4096*(K*r^κ) < shade 3 (512*r) y x*(K*r^κ)) (by positivity)
  have hd := (mul_le_mul_of_nonneg_right hs.le (norm_nonneg (x-y))).trans
    (shade_decay ha (by norm_num : 1 ≤ 3) x y)
  refine h.trans_le ((mul_le_of_le_one_left (CapMass.cap_nonneg hm.density r x)
    (shade_le ha 3 x y)).trans ((sample_ball hm.density hr x).trans ?_))
  refine setIntegral_mono_set hm.density.integrable.integrableOn
    (ae_of_all _ hm.density.nonneg) (Eventually.of_forall ?_)
  intro v hv
  change v ∈ closedBall x r at hv
  change v ∈ closedBall y (reach*r)
  rw [mem_closedBall,dist_eq_norm] at hv ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub v x y).trans (by unfold reach;linarith)

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
