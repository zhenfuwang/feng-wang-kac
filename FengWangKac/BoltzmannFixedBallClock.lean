import FengWangKac.BoltzmannFixedBallMotion

/-! # Choosing a backward interval by its pressure integral -/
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

theorem window {F : ℝ → ℝ} (hs : s ≤ t) (hi : IntegrableOn F (Ioc s t))
    (hm : ∀ z ∈ Ioc s t, K ≤ F z) (hK : 0 ≤ K) (hA : 0 < A)
    (hb : A ≤ K*(t-s)) :
    ∃ a ∈ Ico s t, (∫ z in Ioc a t, F z) = A ∧
      ∀ x ∈ Icc a t, (∫ z in Ioc x t, F z) ≤ A := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr hi) right_mem_uIcc
  rw [uIcc_of_le hs] at hc
  have h₁ : K*(t-s) ≤ ∫ z in Ioc s t, F z := by
    have h₂ := integral_mono_ae (integrableOn_const (C:=K) measure_Ioc_lt_top.ne) hi
      ((ae_restrict_mem measurableSet_Ioc).mono hm)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hs,smul_eq_mul,mul_comm] at h₂
    exact h₂
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hs hc
    (show -A ∈ Icc (∫ z in t..s, F z) (∫ z in t..t, F z) by
      rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hs,intervalIntegral.integral_same]
      exact ⟨neg_le_neg (hb.trans h₁),by linarith⟩)
  dsimp only at he
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le ha.2,neg_inj] at he
  have hat : a < t := ha.2.lt_of_ne (by rintro rfl; simp at he; linarith)
  refine ⟨a,⟨ha.1,hat⟩,he,fun x hx => ?_⟩
  rw [← he]
  refine setIntegral_mono_set (hi.mono_set (Ioc_subset_Ioc_left ha.1)) ?_
    (Eventually.of_forall (Ioc_subset_Ioc_left hx.1))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact hK.trans (hm z (Ioc_subset_Ioc_left ha.1 hz))

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
