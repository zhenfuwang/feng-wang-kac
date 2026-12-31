import FengWangKac.BoltzmannPredictIncrement
import FengWangKac.BoltzmannHSLxdEntropy

/-! # A uniform upper bound on all conditional entropy increments -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}

theorem row_safe (hf : LogSlice f c C a A L) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ i : Fin n,
      RowBound (equilibriumDensity f) δ K i (fun _ => 0) := by
  obtain ⟨K,hK,hu⟩ := one_site_safe hf hδ
  have hg : PositiveDensity (equilibriumDensity f) := thermal_density (heat_pos hf) _
  refine ⟨K,hK,?_⟩
  intro n i F J hs hF hJ hc hi
  obtain ⟨q,hq,he⟩ := site_rep hF hg (positive_count i)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := row_fields hs hF hg hJ hc hi he
  have hh := hu q _ hq (sqrt_nonneg _) h₁ h₂
  rw [h₄,sq_sqrt hJ,h₃] at hh
  exact hh.trans_eq (add_zero _).symm

theorem increment_bound (hf : LogSlice f c C a A L) (hδ : 0 < δ) (I M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ F : Configuration n → ℝ,
      ExchangeableDensity F → EntropyPair F (tensorDensity (equilibriumDensity f)) →
      FisherLaw F I → MomentBound F δ M →
      ∀ j : ℕ, j+1 ≤ n → blockStep (blockD F (equilibriumDensity f)) j ≤ B := by
  obtain ⟨K,hK,hu⟩ := row_safe hf hδ
  have hg : PositiveDensity (equilibriumDensity f) := thermal_density (heat_pos hf) _
  refine ⟨max 0 (K*(1+I^2+M)),le_max_left _ _,?_⟩
  intro n F hs hF hi hm j hj
  have hz : Expected volume (conditionalCharge F (show j ≤ n by omega) (fun _ => 0)) 0 := by
    have he : conditionalCharge F (show j ≤ n by omega) (fun _ => 0) = fun _ => 0 := by
      funext x
      simp [conditionalCharge]
    rw [he]
    exact ⟨integrable_zero _ _ _,by simp⟩
  exact (row_increment hs hF hg hi hm hj ⟨0,by omega⟩ hK (hu _ _) hz).trans
    ((add_zero _).trans_le (le_max_right _ _))

end Late
end FengWangKac.Boltzmann
