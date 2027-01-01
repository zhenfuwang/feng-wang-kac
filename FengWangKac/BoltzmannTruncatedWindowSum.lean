import FengWangKac.BoltzmannTruncatedWindowLayers

/-! # Integrating and counting the layers of a measurable time envelope -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TruncatedWindow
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
open Partial hiding frequency
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}
open MixedWindow
variable {X₀ X₂ Y₂ M₁ M₂ D₃ N₂ N₃ a₄ b₂ : ℝ} {b₃ : ℕ} {F₂ : ℕ → ℝ}
variable {g₂ : ℕ → ℕ} {m₂ : ℕ}
open FrequentWindow
variable {Z₂ : ℝ → ℝ} {q₂ : ℝ}

def action (Z₂ : ℝ → ℝ) (U T : ℝ) (n : ℕ) :=
  ∫ t in Ioc U T, min (Z₂ t) ((2:ℝ)^n)

theorem action_int (hm : Measurable Z₂) (hz : ∀ t, 0 ≤ Z₂ t) (n : ℕ) (U T : ℝ) :
    IntegrableOn (fun t => min (Z₂ t) ((2:ℝ)^n)) (Ioc U T) := by
  refine (integrableOn_const (C := (2:ℝ)^n) measure_Ioc_lt_top.ne).mono'
    (hm.min measurable_const).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (le_min (hz t) (by positivity : 0 ≤ (2:ℝ)^n))]
  exact min_le_right _ _

theorem paid {P : ℕ → Prop} (hm : Measurable Z₂) (hz : ∀ t, 0 ≤ Z₂ t)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (n : ℕ)
    (h : ∀ i, P i → c ≤ (∫ t in Ioc U T, layer Z₂ δ i t)) :
    (FrequentWindow.indices P n).card*c ≤ 2*action Z₂ U T n := by
  classical
  let f := fun i => ∫ t in Ioc U T, layer Z₂ δ i t
  have hh : (FrequentWindow.indices P n).card*c ≤ ∑ i ∈ FrequentWindow.indices P n, f i := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => h i (Finset.mem_filter.mp hi).2
  have hn (i) : 0 ≤ f i := integral_nonneg fun t =>
    indicator_nonneg (fun _ _ => by positivity) _
  refine hh.trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset P (Finset.range (n+1))) (fun i _ _ => hn i)).trans ?_)
  unfold f action
  rw [← integral_finset_sum _ (fun i _ => (layer_int hm δ i U T).integrable),
    ← integral_const_mul]
  exact integral_mono (integrable_finset_sum _ (fun i _ => (layer_int hm δ i U T).integrable))
    ((action_int hm hz n U T).integrable.const_mul _) (fun _ => upper hδ hδ' (hz _) n)

end TruncatedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
