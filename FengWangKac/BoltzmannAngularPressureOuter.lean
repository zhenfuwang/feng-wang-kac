import FengWangKac.BoltzmannAngularPressureRegular
import FengWangKac.BoltzmannTransverseMassDirectional

/-! # Normalizing the exterior pressure as a subprobability -/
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
namespace AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}

theorem outer_integrable (hf : Density f) (hk : 0 < κ) (ha : 0 < a) (x : Velocity) :
    Integrable (outer f x κ a) := by
  have hi := potential_int hf ha (neg_nonpos.mpr hk.le) x
  rw [outer,integrable_indicator_iff measurableSet_closedBall.compl]
  exact hi.congr (ae_of_all _ fun w => by
    dsimp only [LocalMass.Interior.kernel]
    rw [norm_sub_rev,mul_comm])

def total (g : Velocity → ℝ) (B : ℝ) := (∫ w, g w) + B

def normalize (g : Velocity → ℝ) (B : ℝ) (w : Velocity) :=
  (total g B)⁻¹ * g w

theorem total_pos (hg : ∀ w, 0 ≤ g w) (hB : 0 < B) :
    0 < total g B := add_pos_of_nonneg_of_pos (integral_nonneg hg) hB

theorem source (hf : Density f) (hk : 0 < κ) (ha : 0 < a) (hB : 0 < B) (x : Velocity) :
    Transverse.Source (normalize (outer f x κ a) B) x := by
  have hn := outer_nonneg hf x κ a
  have hp := total_pos hn hB
  have hm : Measurable (outer f x κ a) :=
    (LocalMass.Interior.kernel_meas hf x κ).indicator measurableSet_closedBall.compl
  refine ⟨measurable_const.mul hm,fun w => mul_nonneg (by positivity) (hn w),
    (outer_integrable hf hk ha x).const_mul _,?_⟩
  unfold normalize
  rw [integral_const_mul,inv_mul_le_iff₀ hp,mul_one]
  exact le_add_of_nonneg_right hB.le

end AngularPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
