import FengWangKac.BoltzmannCriticalTailGlobal

/-! # Continuous exterior excess and its primitive on time windows -/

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

theorem diff (hf : Density f) (hg : Density g) (hM : 0 < M) (U : ℝ) :
    remainder M U f - remainder M U g ≤ velocityL1 f g := by
  unfold remainder velocityL1
  have hi := outer_int hf hM U
  have hj := outer_int hg hM U
  rw [← integral_sub hi hj]
  refine integral_mono (hi.sub hj) (hf.integrable.sub hg.integrable).abs (fun v => ?_)
  change outer M f U v - outer M g U v ≤ |f v-g v|
  by_cases hu : U ≤ bracket v
  · simp only [outer,Set.indicator,mem_setOf_eq,hu,↓reduceIte,Superlevel.excess]
    rw [sub_le_iff_le_add]
    exact max_le (by linarith only [le_abs_self (f v-g v),le_max_left (g v-M) 0])
      (add_nonneg (abs_nonneg _) (le_max_right _ _))
  simp [outer,Set.indicator,hu]

/-- Extend to negative times by a constant for use with the fundamental theorem of calculus. -/
def exterior (u : ℝ → Velocity → ℝ) (M U t : ℝ) := remainder M U (u (max 0 t))

theorem nonnegative (u : ℝ → Velocity → ℝ) (M U t : ℝ) : 0 ≤ exterior u M U t :=
  integral_nonneg fun v => indicator_nonneg (fun w _ => excess_nn _ _ w) v

theorem continuous (hl : S.Limit φ u) (hM : 0 < M) (U : ℝ) :
    Continuous (exterior u M U) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hh : Tendsto (fun y => S.modulus*|max 0 y-max 0 t|) (𝓝 t) (𝓝 0) := by
    have he : Continuous (fun y : ℝ => S.modulus*|max 0 y-max 0 t|) := by fun_prop
    simpa using he.tendsto t
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => dist_nonneg) ?_
  intro y
  dsimp only
  rw [Real.dist_eq,abs_le]
  have hy := le_max_left (0:ℝ) y
  have ht := le_max_left (0:ℝ) t
  have h₁ := diff (hl.density _ hy) (hl.density _ ht) hM U
  have h₂ := diff (hl.density _ ht) (hl.density _ hy) hM U
  rw [velocityL1_comm] at h₂
  have h₃ := hl.lipschitz hy ht
  unfold exterior
  constructor <;> linarith only [h₁,h₂,h₃]

theorem primitive (hc : Continuous F₁) (s t : ℝ) :
    HasDerivAt (fun y => ∫ x in s..y, F₁ x) (F₁ t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
