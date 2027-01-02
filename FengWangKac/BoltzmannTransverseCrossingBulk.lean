import FengWangKac.BoltzmannTransversePeakSmooth
import FengWangKac.BoltzmannTransverseDecayPropagation
import FengWangKac.BoltzmannMassCrossingClosure

/-! # The bulk condition follows from the conserved energy -/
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
namespace TransverseCrossing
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
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
open Appendix.Regularized
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open MassCrossing

theorem transfer (h : Transverse.Bulk f R) (he : f =ᵐ[volume] g) : Transverse.Bulk g R :=
  h.trans_eq (integral_congr_ae (ae_restrict_of_ae he))

theorem bulk (hf : LogSlice f c C a A L) (hR : 1 ≤ R) (hJ : 4*J ≤ R^2)
    (he : (∫ v, ‖v‖^2*f v) ≤ J) : Transverse.Bulk f R := by
  let S := closedBall (0:Velocity) R
  have hi := hf.density.integrable
  have hm : MeasurableSet S := measurableSet_closedBall
  have hh := LongTime.energy_int hf.density hf.bounds
  have ht : R^2 * (∫ v in Sᶜ, f v) ≤ J := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (hi.integrableOn.const_mul _) hh.integrableOn hm.compl
      ?_).trans ((setIntegral_le_integral hh
        (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (hf.density.pos v).le)).trans he)
    intro v hv
    rw [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] at hv
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv.le _) (hf.density.pos _).le
  have ht' : (∫ v in Sᶜ, f v) ≤ 1/4 := by
    apply (mul_le_mul_iff_right₀ (show 0 < R^2 by positivity)).mp
    linarith only [hJ,ht]
  have hs := integral_add_compl hm hi
  rw [hf.density.mass] at hs
  change 3/4 ≤ ∫ v in S, f v
  linarith only [hs,ht']

structure Data (f : Velocity → ℝ) (U J a ε₀ κ : ℝ) (n₁ : ℕ) : Prop where
  energy : (∫ v, ‖v‖^2*f v) ≤ J
  large : CapMass.Growth f 0 (U-1) κ
  small : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁

end TransverseCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
