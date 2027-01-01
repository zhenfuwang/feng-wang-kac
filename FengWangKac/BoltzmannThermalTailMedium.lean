import FengWangKac.BoltzmannThermalTailLocal
import FengWangKac.BoltzmannHSLlEntropy

/-! # Control of the intermediate levels by relative entropy -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}

theorem distance (hf : Density f) (hT : 0 < τ)
    (hM : (0:ℝ) < M) (ha : thermalScale τ ≤ M) (w : Velocity) :
    tail M f ≤ velocityL1 f (thermal τ w) := by
  refine integral_mono (excess_int hf hM.le)
    ((hf.integrable.sub' (thermal_density hT w).integrable).abs) (fun v => ?_)
  have hw : thermal τ w v ≤ M :=
    (bell_cap (thermalScale_pos hT).le (by positivity : 0 ≤ 1/(2*τ)) (v-w)).trans ha
  exact max_le ((sub_le_sub_left hw _).trans (le_abs_self _)) (abs_nonneg _)

theorem medium (hP : 3 < P) (hX : 1 ≤ X) (hT : 0 < τ)
    (ha : (thermalScale τ)^(P-1) ≤ X) (hf : Density f)
    (hd : velocityL1 f (thermal τ w) ≤ V₀^(1-P))
    (hM : 0 < M) (hm : M ≤ V₀) : tail M f ≤ X*M^(1-P) := by
  have hh : 0 < P-1 := by linarith only [hP]
  rcases le_total (thermalScale τ) M with hz|hz
  · exact (distance hf hT hM hz w).trans (hd.trans
      ((Real.rpow_le_rpow_of_nonpos hM hm (by linarith only [hP] : 1-P ≤ 0)).trans
        (le_mul_of_one_le_left (by positivity) hX)))
  have he := (Real.rpow_le_rpow hM.le hz hh.le).trans ha
  rw [show 1-P = -(P-1) by ring,Real.rpow_neg hM.le,← div_eq_mul_inv]
  exact (tail_le_one hf hM).trans ((one_le_div (by positivity)).mpr he)

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
