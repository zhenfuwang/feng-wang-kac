import FengWangKac.BoltzmannStaticCompact

/-! # Approximating the variation distance by a single selected test -/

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

def read (f ξ : Velocity → ℝ) := ∫ v, ξ v * f v

theorem read_range (hf : Density f) (hξ : Comparison.UnitTest ξ) : read f ξ ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg (fun v => mul_nonneg (hξ.range v).1 (hf.nonneg v)),
    (integral_mono (hξ.integrable hf.integrable) hf.integrable
      fun v => mul_le_of_le_one_left (hf.nonneg v) (hξ.range v).2).trans_eq hf.mass⟩

theorem read_le (hf : Density f) (hg : Density g) (hξ : Comparison.UnitTest ξ) :
    read f ξ - read g ξ ≤ positiveMass f g := by
  rw [read,read,← integral_sub (hξ.integrable hf.integrable) (hξ.integrable hg.integrable)]
  refine integral_mono ((hξ.integrable hf.integrable).sub (hξ.integrable hg.integrable))
    (positiveMass_int hf hg) fun v => ?_
  change ξ v * f v - ξ v * g v ≤ max 0 (f v-g v)
  rw [← mul_sub]
  rcases le_total 0 (f v-g v) with h|h
  · exact (mul_le_of_le_one_left h (hξ.range v).2).trans (le_max_right _ _)
  exact (mul_nonpos_of_nonneg_of_nonpos (hξ.range v).1 h).trans (le_max_left _ _)

def select (f g : Velocity → ℝ) := {v | g v < f v}.indicator (fun _ => (1:ℝ))

theorem select_test (hf : Density f) (hg : Density g) :
    Comparison.UnitTest (select f g) := by
  refine ⟨measurable_const.indicator (measurableSet_lt hg.measurable hf.measurable),fun v => ?_⟩
  simp only [select,Set.indicator,Set.mem_setOf_eq]
  split <;> simp

theorem select_price (hf : Density f) (hh : Density h) (hg : Density g) :
    positiveMass f g ≤ velocityL1 f h +
      (read f (select h g) - read g (select h g)) := by
  have hs := select_test hh hg
  have hi := hs.integrable hf.integrable
  have hj := hs.integrable hg.integrable
  rw [read,read,← integral_sub hi hj,velocityL1,
    ← integral_add (hf.integrable.sub' hh.integrable).abs (hi.sub' hj)]
  refine integral_mono (positiveMass_int hf hg)
    ((hf.integrable.sub hh.integrable).abs.add (hi.sub hj)) fun v => ?_
  change max 0 (f v-g v) ≤ |f v-h v| + (select h g v * f v - select h g v * g v)
  simp only [select,Set.indicator,Set.mem_setOf_eq]
  split <;> apply max_le <;> linarith [le_abs_self (f v-h v),neg_le_abs (f v-h v)]

end Static
end Late
end FengWangKac.Boltzmann
