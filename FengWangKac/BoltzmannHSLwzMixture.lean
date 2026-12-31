import FengWangKac.BoltzmannHSLwzReplace

/-! # Fubini and tensorization for random absolutely continuous laws -/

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

variable {a₁ a₂ : ℝ}

variable {T₂ : Configuration n × Configuration k → ℝ}
variable {T₃ : Configuration n × Configuration (k+1) → ℝ}
variable {Y₂ : (ℕ → Velocity) × Configuration k → ℝ}
variable {H₁ : Configuration n → ℝ}

variable {R₂ : Ω → Velocity → ℝ}

theorem product_measurable (hm : Measurable (Function.uncurry R₁)) (k : ℕ) :
    Measurable (fun p : Ω × Configuration k => tensorDensity (R₁ p.1) p.2) := by
  unfold tensorDensity
  exact Finset.measurable_prod _ fun i _ =>
    hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem product_integrable [IsProbabilityMeasure μ]
    (hm : Measurable (Function.uncurry R₁)) (hf : ∀ x, Density (R₁ x)) (k : ℕ) :
    Integrable (fun p : Ω × Configuration k => tensorDensity (R₁ p.1) p.2)
      (μ.prod volume) := by
  have ht (x) := tensorDensity_nonneg (hf x).nonneg (N := k)
  refine (integrable_prod_iff (product_measurable hm k).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x => tensorDensity_integrable (hf x).integrable,?_⟩
  simp only [Real.norm_of_nonneg (ht _ _),tensorDensity_mass_one (hf _).mass]
  exact integrable_const _

theorem mixed_test [IsProbabilityMeasure μ]
    (hm : Measurable (Function.uncurry R₁)) (hf : ∀ x, Density (R₁ x))
    (ht : Measurable P₀) (hb : ∀ V, ‖P₀ V‖ ≤ 1) :
    Integrable (fun x => tensorTest (R₁ x) P₀) μ ∧
    (∫ x, tensorTest (R₁ x) P₀ ∂μ) =
      ∫ V, P₀ V * ∫ x, tensorDensity (R₁ x) V ∂μ := by
  have hh := (product_integrable (μ := μ) hm hf k).bdd_mul
    (ht.comp measurable_snd).aestronglyMeasurable ⟨1,fun p => hb p.2⟩
  refine ⟨hh.integral_prod_left,(integral_prod _ hh).symm.trans
    ((integral_prod_symm _ hh).trans ?_)⟩
  simp only [Function.comp_apply,integral_const_mul]

theorem mixed_test_compare [IsProbabilityMeasure μ]
    (hm : Measurable (Function.uncurry R₁)) (hf : ∀ x, Density (R₁ x))
    (hm' : Measurable (Function.uncurry R₂)) (hf' : ∀ x, Density (R₂ x))
    (ht : Measurable P₀) (hb : ∀ V, ‖P₀ V‖ ≤ 1)
    (he : Expected μ (fun x => velocityL1 (R₁ x) (R₂ x)) ε) :
    |(∫ x, tensorTest (R₁ x) P₀ ∂μ) - ∫ x, tensorTest (R₂ x) P₀ ∂μ| ≤ k * ε := by
  rw [← integral_sub (mixed_test hm hf ht hb).1 (mixed_test hm' hf' ht hb).1,
    ← Real.norm_eq_abs]
  have h := he.scale (Nat.cast_nonneg k)
  refine (norm_integral_le_of_norm_le h.integrable ?_).trans h.le
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact tensorTest_compare (hf x) (hf' x) ht hb

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
