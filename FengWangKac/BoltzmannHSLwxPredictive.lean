import FengWangKac.BoltzmannHSLwxLabels

/-! # The martingale of predictive densities -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

variable {F₁ G₁ : Configuration (k+1) → ℝ}

variable {B₁ : Configuration k → Velocity → ℝ}
variable {T₁ : Configuration k × Velocity → ℝ}

variable {m : ℕ} {S : Sequence A₁}
variable {B₂ : ℕ → Configuration k → Velocity → ℝ}

variable {B : ∀ n, Conditional A₁ I n}
variable {f₂ : (ℕ → Velocity) → Velocity → ℝ}
variable {Y₁ : (ℕ → Velocity) × Velocity → ℝ}

def predict (B : ∀ n, Conditional A₁ I n) (n : ℕ) (x : ℕ → Velocity) : Velocity → ℝ :=
  (B n).kernel (firstLabels n x)

theorem predict_meas (B : ∀ n, Conditional A₁ I n) (n : ℕ) :
    Measurable (Function.uncurry (predict B n)) :=
  (B n).joint.comp (((measurable_firstLabels n).comp measurable_fst).prodMk measurable_snd)

theorem predict_density (B : ∀ n, Conditional A₁ I n) (n : ℕ) (x : ℕ → Velocity) :
    Density (predict B n x) := (B n).density _

theorem predict_cost (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) (n : ℕ) :
    MeanCost S.μ (predict B n) (I^2) :=
  (B n).cost.pull (S.prefix n)

theorem joint_int [IsProbabilityMeasure μ] (hm : Measurable (Function.uncurry R₁))
    (hf : ∀ x, Density (R₁ x)) :
    Integrable (Function.uncurry R₁) (μ.prod volume) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x => (hf x).integrable,?_⟩
  simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg ((hf _).nonneg _),(hf _).mass]
  exact integrable_const _

def forecast (B : ∀ n, Conditional A₁ I n) (n : ℕ) := Function.uncurry (predict B n)

theorem forecast_int (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) (n : ℕ) :
    Integrable (forecast B n) (S.μ.prod volume) :=
  joint_int (predict_meas B n) (predict_density B n)

theorem forecast_mass (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) (n : ℕ) :
    (∫ p, forecast B n p ∂S.μ.prod volume) = 1 := by
  rw [integral_prod _ (forecast_int S B n)]
  simp only [forecast,Function.uncurry_apply_pair,(predict_density B n _).mass,
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

theorem forecast_test (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) (hm : Measurable T₁)
    (hb : ∀ p, ‖T₁ p‖ ≤ M) (hkn : k ≤ n) (hnm : n ≤ m) :
    (∫ p, T₁ (firstLabels k p.1,p.2) * forecast B n p ∂S.μ.prod volume) =
      ∫ x, T₁ (firstLabels k x,x m) ∂S.μ := by
  have h₁ : Measurable (fun p : (ℕ → Velocity) × Velocity => T₁ (firstLabels k p.1,p.2)) :=
    hm.comp (((measurable_firstLabels k).comp measurable_fst).prodMk measurable_snd)
  have h₂ := (forecast_int S B n).bdd_mul h₁.aestronglyMeasurable ⟨M,fun _ => hb _⟩
  rw [integral_prod _ h₂]
  have h₃ := hm.comp (((select_regular (Fin.castLEEmb hkn)).continuous.measurable.comp
    measurable_fst).prodMk measurable_snd)
  exact (B n).test_future S hnm h₃ (fun _ => hb _)

/-- Martingale identity tested against functions of a finite prefix and the
independent velocity variable, with no conditioning on a null configuration. -/
theorem forecast_martingale (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (hm : Measurable T₁) (hb : ∀ p, ‖T₁ p‖ ≤ M) (hkn : k ≤ n) :
    (∫ p, T₁ (firstLabels k p.1,p.2) * forecast B n p ∂S.μ.prod volume) =
      ∫ p, T₁ (firstLabels k p.1,p.2) * forecast B k p ∂S.μ.prod volume :=
  (forecast_test S B hm hb hkn le_rfl).trans (forecast_test S B hm hb le_rfl hkn).symm

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
