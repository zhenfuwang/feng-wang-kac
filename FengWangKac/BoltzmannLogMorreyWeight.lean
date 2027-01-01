import FengWangKac.BoltzmannLogMorreyRefinement
import FengWangKac.BoltzmannCriticalBandDynamic

/-! # Velocity-dependent scale parameters with a slowly varying cap threshold -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

def size (D : ℝ) (y : Velocity) := D+‖y‖

theorem size_ge (D : ℝ) (y : Velocity) : D ≤ size D y :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem size_pos (hD : 1 ≤ D) (y : Velocity) : 0 < size D y :=
  zero_lt_one.trans_le (hD.trans (size_ge _ _))

theorem gentle (hs : 0 < s) : ∃ D₀ ≥ (1:ℝ), ∀ ⦃D : ℝ⦄, D₀ ≤ D →
    ∀ ⦃y z : Velocity⦄, ‖z-y‖ ≤ 1 → (size D z)^(-s) ≤ 2*(size D y)^(-s) := by
  let c := (1/2:ℝ)^(s⁻¹)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have he : c^(-s) = 2 := by
    unfold c
    rw [Real.rpow_neg (by positivity : 0 ≤ (1/2:ℝ)^(s⁻¹)),
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2),inv_mul_cancel₀ hs.ne',Real.rpow_one]
    norm_num
  refine ⟨max 1 (1/(1-c)),le_max_left _ _,?_⟩
  intro D hD y z h
  have h₀ := (le_max_left _ _).trans hD
  have h₁ := (div_le_iff₀ (sub_pos.mpr hc')).mp
    (((le_max_right _ _).trans hD).trans (size_ge D y))
  have h₂ : c*size D y ≤ size D z := by
    have ht := norm_sub_norm_le y z
    rw [norm_sub_rev] at ht
    unfold size at *
    linarith only [ht,h,h₁]
  exact (Real.rpow_le_rpow_of_nonpos (mul_pos hc (size_pos h₀ y)) h₂
    (neg_nonpos.mpr hs.le)).trans_eq (by rw [Real.mul_rpow hc.le (size_pos h₀ y).le,he])

def knob (D θ : ℝ) (y : Velocity) := (size D y)^(-θ⁻¹)

theorem knob_pos (hD : 1 ≤ D) (θ : ℝ) (y : Velocity) : 0 < knob D θ y :=
  Real.rpow_pos_of_pos (size_pos hD y) _

theorem knob_scale (hD : 1 ≤ D) (θ m : ℝ) (y : Velocity) :
    (knob D θ y)^m = (size D y)^(-(m/θ)) := by
  rw [knob,← Real.rpow_mul (size_pos hD y).le]
  congr 1
  ring

theorem knob_center (hD : 1 ≤ D) (hθ : 0 < θ) (y : Velocity) :
    2+‖y‖ ≤ 3*(knob D θ y)^(-θ) := by
  rw [knob_scale hD,neg_div,neg_neg,div_self hθ.ne',Real.rpow_one,size]
  linarith [norm_nonneg y]

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
