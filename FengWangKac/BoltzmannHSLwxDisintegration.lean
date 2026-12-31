import FengWangKac.BoltzmannHSLwxRow

/-! # Disintegration with a sharp average conditional Fisher bound -/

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

/-- Predictive density of an extra label given a configuration of k velocities. -/
structure Conditional (U : ∀ k, Configuration k → ℝ) (I : ℝ) (k : ℕ) where
  kernel : Configuration k → Velocity → ℝ
  joint : Measurable (Function.uncurry kernel)
  density : ∀ W, Density (kernel W)
  cost : MeanCost (blockLaw (U k)) kernel (I^2)
  test : ∀ (T : Configuration k × Velocity → ℝ) (M : ℝ),
    Measurable T → (∀ p, ‖T p‖ ≤ M) →
    (∫ W, ∫ v, T (W,v) * kernel W v ∂volume ∂blockLaw (U k)) =
      ∫ V, T (select (observe k) V,V 0) ∂blockLaw (U (k+1))

theorem Consistent.conditional (hu : Consistent A₁ I) (k : ℕ) :
    Nonempty (Conditional A₁ I k) := by
  obtain ⟨F,hm,hn,he,hf⟩ := (hu.law (k+1)).represents
  let q := row F
  have hh : Measurable (Function.uncurry q) := row_meas hm
  have hp (W : Configuration k) (v : Velocity) : 0 ≤ q W v := hn _
  have hd := row_marginal hf.integrable he hu
  refine ⟨⟨normalized q,normalized_meas hh,normalized_probability hh hp,
    normalized_cost hh hd (hu.law k) hf.sections,fun T M hT hb => ?_⟩⟩
  rw [(hu.law k).integral,(hu.law (k+1)).integral]
  refine Eq.trans ?_ (row_test hf.integrable he hT hb)
  refine integral_congr_ae ?_
  filter_upwards [hd,(row_int hf.integrable).prod_right_ae] with W hW hq
  rw [← hW,← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [normalized_mul (R₁ := q) hq (hp W)] with v hv
  rw [mul_assoc,hv]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
