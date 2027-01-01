import FengWangKac.BoltzmannCriticalWindowOrders

/-! # The selected velocity cutoff outgrows a power beyond the inspection range -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}

theorem speed_large (hz : 0 < z) (hd : 0 < δ) (hW : 0 < W₀)
    (hM : 0 < M) (he : z ≤ δ*M^(-(ε*(3*W₀)))) :
    M^ε ≤ speed δ z W₀ := by
  have hx := lt_min hd hz
  have hp := (min_le_right δ z).trans he
  rw [Real.rpow_neg hM.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm,
    ← le_div_iff₀ hx] at hp
  have hh := Real.rpow_le_rpow (by positivity) hp (by positivity : 0 ≤ (3*W₀)⁻¹)
  rw [Real.rpow_mul hM.le,Real.rpow_rpow_inv (by positivity) (by positivity)] at hh
  exact hh

theorem large (hQ : 3 ≤ Q) (hd : 0 < d) (hq : Q-3 < d*(Q-P))
    (hB : 0 < B) (hδ : 0 < δ) (hW : 0 < W₀) :
    ∃ ε > (0:ℝ), ∀ᶠ M : ℝ in atTop, ∀ U > (0:ℝ), U^d ≤ M →
      M^ε ≤ speed δ (B*U^(Q-3)*M^(P-Q)) W₀ := by
  have h₁ := (div_lt_iff₀ hd).mpr (show Q-3 < (Q-P)*d by linarith only [hq])
  have h₂ := sub_pos.mpr h₁
  have hw : 0 < 3*W₀ := by positivity
  obtain ⟨ε,hε,he⟩ := exists_between (div_pos h₂ hw)
  have hh := (lt_div_iff₀ hw).mp he
  have hx := BalanceTail.powers
    (show (Q-3)/d+(P-Q) < -(ε*(3*W₀)) by linarith only [hh]) hδ B
  refine ⟨ε,hε,?_⟩
  filter_upwards [hx,eventually_gt_atTop 0] with M hm hM
  intro U hU hu
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ U^d) hu
    (div_nonneg (sub_nonneg.mpr hQ) hd.le)
  rw [← Real.rpow_mul hU.le,mul_div_cancel₀ _ hd.ne'] at hp
  rw [Real.rpow_add hM,← mul_assoc] at hm
  exact speed_large (by positivity) hδ hW hM
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hB.le) (by positivity)).trans hm.le)

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
