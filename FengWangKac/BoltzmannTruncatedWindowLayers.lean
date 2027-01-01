import FengWangKac.BoltzmannFrequentWindowGlobal

/-! # Dyadic lower tails of a truncated time integral -/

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

def layer (Z₂ : ℝ → ℝ) (δ : ℝ) (i : ℕ) :=
  {t | δ*2^i ≤ Z₂ t}.indicator (fun _ => δ*(2:ℝ)^i)

theorem upper (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : 0 ≤ Z₂ t) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), layer Z₂ δ i t ≤ 2*min (Z₂ t) ((2:ℝ)^n) := by
  have aux (k : ℕ) :
      ∑ i ∈ Finset.range k, layer Z₂ δ i t ≤ 2*Z₂ t ∧
      ∑ i ∈ Finset.range k, layer Z₂ δ i t ≤ δ*(2:ℝ)^k := by
    induction k with
    | zero => simp only [Finset.range_zero,Finset.sum_empty]; constructor <;> positivity
    | succ k ih =>
      rw [Finset.sum_range_succ,pow_succ]
      by_cases he : δ*2^k ≤ Z₂ t
      · rw [layer,indicator_of_mem (show t ∈ {s | δ*2^k ≤ Z₂ s} from he)]
        constructor <;> linarith only [ih.2,he]
      rw [layer,indicator_of_notMem (show t ∉ {s | δ*2^k ≤ Z₂ s} from he),add_zero]
      exact ⟨ih.1,ih.2.trans (by linarith only [show 0 ≤ δ*2^k by positivity])⟩
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine le_min (aux _).1 ((aux _).2.trans ?_)
  rw [pow_succ,mul_comm _ (2:ℝ)]
  exact mul_le_of_le_one_left (by positivity) hδ'

theorem layer_int (hm : Measurable Z₂) (δ : ℝ) (i : ℕ) (U T : ℝ) :
    IntegrableOn (layer Z₂ δ i) (Ioc U T) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable.indicator
    (measurableSet_le measurable_const hm)

theorem integral_layer (hm : Measurable Z₂) (δ : ℝ) (i : ℕ) (U T : ℝ) :
    (∫ t in Ioc U T, layer Z₂ δ i t) =
      δ*2^i*volume.real (Ioc U T ∩ {t | δ*2^i ≤ Z₂ t}) := by
  have hs : MeasurableSet {t | δ*2^i ≤ Z₂ t} := measurableSet_le measurable_const hm
  rw [layer,integral_indicator hs,Measure.restrict_restrict hs,setIntegral_const,
    inter_comm,smul_eq_mul,mul_comm]

end TruncatedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
