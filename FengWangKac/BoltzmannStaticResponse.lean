import FengWangKac.BoltzmannStaticNet

/-! # The largest discrepancy over a finite menu of empirical tests -/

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
open Continuation.Viscosity Continuation.Viscosity.Comparison
namespace Static
variable {x₀ y₀ w₀ z₀ H₁ P₀ D₁ Q₁ S₀ m₀ : ℝ} {k₁ : ℕ} {ξ η : Velocity → ℝ}
variable {T₁ : Finset (Velocity → ℝ)} {r₁ : ℝ}
open Sharp.Rosenthal

theorem Menu.ne (hT : Menu T₁) : T₁.Nonempty := ⟨0,hT.zero⟩

def Menu.response (hT : Menu T₁) (g : Velocity → ℝ) : Configuration n → ℝ :=
  T₁.sup' hT.ne fun ξ V => Boltzmann.sampleMean ξ V - read g ξ

theorem Menu.meas (hT : Menu T₁) (g : Velocity → ℝ) (n : ℕ) :
    Measurable (hT.response (n := n) g) :=
  Finset.measurable_sup' hT.ne fun ξ hξ =>
    (measurable_sampleMean (hT.unit ξ hξ).meas).sub measurable_const

theorem Menu.le (hT : Menu T₁) (hξ : ξ ∈ T₁) (g : Velocity → ℝ) (V : Configuration n) :
    Boltzmann.sampleMean ξ V - read g ξ ≤ hT.response g V :=
  Finset.le_sup' (fun ξ V => Boltzmann.sampleMean ξ V - read g ξ) hξ V

theorem Menu.nonneg (hT : Menu T₁) (g : Velocity → ℝ) (V : Configuration n) :
    0 ≤ hT.response g V := by
  simpa [Boltzmann.sampleMean,sampleSum,read] using hT.le hT.zero g V

theorem sample_le (hξ : Comparison.UnitTest ξ) (V : Configuration n) :
    Boltzmann.sampleMean ξ V ≤ 1 := by
  have hh : sampleSum ξ V ≤ n := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hξ.range (V i)).2))
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  rcases eq_or_ne n 0 with hz|hz
  · simp [hz]
  exact (inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0)).le

theorem Menu.bound (hT : Menu T₁) (hg : Density g) (V : Configuration n) :
    ‖hT.response g V‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hT.nonneg _ _),response,Finset.sup'_apply]
  refine Finset.sup'_le _ _ fun ξ hξ => ?_
  have ht := hT.unit ξ hξ
  exact (sub_le_self _ (read_range hg ht).1).trans (sample_le ht V)

theorem Menu.integrable (hT : Menu T₁) (hg : Density g) (hi : Integrable F) :
    Integrable (fun V => hT.response g V * F V) :=
  hi.bdd_mul (hT.meas _ _).aestronglyMeasurable ⟨1,hT.bound hg⟩

end Static
end Late
end FengWangKac.Boltzmann
