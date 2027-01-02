import FengWangKac.BoltzmannFixedBallMoving

/-! # A whole interval of large translation increments at a sampled radius -/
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

theorem ratio (hu : κ < 3) :
    ∃ J ≥ (2:ℝ), ∀ U ≥ J, 1024*U^κ ≤ U^3 := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((eventually_ge_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hu)).eventually (eventually_ge_atTop 1024)))
  refine ⟨J,(hJ _ le_rfl).1,fun U hU => ?_⟩
  obtain ⟨h₁,h₂⟩ := hJ U hU
  rw [Real.rpow_sub (by linarith : 0 < U),Real.rpow_ofNat,le_div_iff₀ (by positivity)] at h₂
  exact h₂

theorem sample_gap (hl : S.Limit φ u) (hs : 0 ≤ s) (hk : 0 < κ) (hK : 0 < K)
    (hr : r ∈ Ioc (0:ℝ) 1) (hJ : 2 ≤ J) (hj : ∀ U ≥ J, 1024*U^κ ≤ U^3)
    (hlo : J*r ≤ R) (hhi : R ≤ B*r) (ht : t ∈ Ioo s T)
    (hc : ∀ a ≥ 2*r, CapMass.path u a t ≤ K*a^κ)
    (hp : K*r^κ/2 < CapMass.path u r t) :
    t ∈ anyCenter (Gap κ) u s T R (K/(8*B^κ)) := by
  have h₀ := hs.trans ht.1.le
  have hr' := hr.1
  have h₁ : J ≤ R/r := (le_div_iff₀ hr').mpr hlo
  have h₂ : R/r ≤ B := (div_le_iff₀ hr').mpr hhi
  have hu := hJ.trans h₁
  have hu' : 0 < R/r := by linarith
  have hR : 0 < R := lt_of_lt_of_le (mul_pos (by linarith : 0 < J) hr') hlo
  obtain ⟨x,hx⟩ := CapMass.exists_peak hl h₀ hr' hr.2
  rw [CapMass.path,hx.eq] at hp
  obtain ⟨z,hz,hv⟩ := FisherRate.jump_at_cap (hl.density _ h₀) hK hr' hu (hj _ h₁)
    (hc _ (mul_le_mul_of_nonneg_right hu hr'.le)) hp
  rw [one_mul,div_mul_cancel₀ _ hr'.ne'] at hv
  rw [div_mul_cancel₀ _ hr'.ne'] at hz
  exact ⟨ht,x,z,hz,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hK.le (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hu'.le h₂ hk.le) (by norm_num))) (by positivity)) hv⟩

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
