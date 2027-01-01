import FengWangKac.BoltzmannCriticalTailCriterion

/-! # Converting exterior excess to joint superlevel volumes -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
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

def region (M U : ℝ) (f : Velocity → ℝ) := {v | U ≤ bracket v ∧ M < f v}

theorem outer_int (hf : Density f) (hM : 0 < M) (U : ℝ) : Integrable (outer M f U) :=
  (excess_int hf hM.le).indicator (measurableSet_le measurable_const (by unfold bracket; fun_prop))

theorem region_int (hf : Density f) (hM : 0 < M) (U : ℝ) :
    Integrable ((region M U f).indicator (fun _ => (1:ℝ))) := by
  have he : (region M U f).indicator (fun _ => (1:ℝ)) =
      {v | U ≤ bracket v}.indicator (Superlevel.gate M f) := by
    ext v
    by_cases hu : U ≤ bracket v <;> simp [region,Set.indicator,Superlevel.gate,hu]
  rw [he]
  exact (gate_int hf hM).indicator
    (measurableSet_le measurable_const (by unfold bracket; fun_prop))

def remainder (M U : ℝ) (f : Velocity → ℝ) := ∫ v, outer M f U v

theorem layer (hf : Density f) (hM : 0 < M) (U : ℝ) :
    remainder M U f ≤ M*volume.real (region M U f)+remainder (2*M) U f := by
  have hm := hf.measurable
  have hh : MeasurableSet (region M U f) := by
    exact (measurableSet_le measurable_const
      (show Measurable bracket by unfold bracket; fun_prop)).inter
      (measurableSet_lt measurable_const hm)
  have hi := (region_int hf hM U).const_mul M
  have he := outer_int hf (by positivity : 0 < 2*M) U
  have h : remainder M U f ≤ ∫ v, M*((region M U f).indicator (fun _ => (1:ℝ))) v +
      outer (2*M) f U v := by
    refine integral_mono (outer_int hf hM U) (hi.add he) (fun v => ?_)
    dsimp only [Pi.add_apply]
    by_cases hv : U ≤ bracket v
    · by_cases hx : M < f v
      · simp only [outer,Set.indicator,region,mem_setOf_eq,hv,hx,and_self,↓reduceIte,
          Superlevel.excess,max_eq_left (sub_nonneg.mpr hx.le),mul_one]
        linarith only [le_max_left (f v-2*M) 0]
      simp [outer,Set.indicator,region,hv,hx,Superlevel.excess,
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
    simp [outer,region,hv,Set.indicator]
  rw [integral_add hi he,integral_const_mul,integral_indicator hh,
    setIntegral_const,smul_eq_mul,mul_one] at h
  exact h

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
