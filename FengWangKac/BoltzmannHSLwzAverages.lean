import FengWangKac.BoltzmannHSLwzBlock

/-! # Bounds on test averages with respect to random one-label densities -/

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

variable {T₄ : Ω × Velocity → ℝ} {R₂ : Ω → Velocity → ℝ}

theorem unit_average (hf : Density f₁) (hg : ∀ v, ‖g₁ v‖ ≤ 1) :
    ‖∫ v, g₁ v * f₁ v‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le hf.integrable ?_).trans_eq hf.mass
  filter_upwards with v
  rw [norm_mul,Real.norm_of_nonneg (hf.nonneg v)]
  exact mul_le_of_le_one_left (hf.nonneg v) (hg v)

theorem unit_average_diff (hf : Density f₁) (hg : Density g₁)
    (hm : Measurable j₁) (hj : ∀ v, ‖j₁ v‖ ≤ 1) :
    |(∫ v, j₁ v * f₁ v) - ∫ v, j₁ v * g₁ v| ≤ velocityL1 f₁ g₁ := by
  rw [← integral_sub (hf.integrable.bdd_mul hm.aestronglyMeasurable ⟨_,hj⟩)
    (hg.integrable.bdd_mul hm.aestronglyMeasurable ⟨_,hj⟩),← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hf.integrable.sub hg.integrable).abs ?_
  filter_upwards with v
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (f₁ v-g₁ v)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hj v)

theorem unit_average_int [IsProbabilityMeasure μ]
    (hm : Measurable (Function.uncurry R₁)) (hf : ∀ x, Density (R₁ x))
    (ht : Measurable T₄) (hb : ∀ p, ‖T₄ p‖ ≤ 1) :
    Integrable (fun x => ∫ v, T₄ (x,v) * R₁ x v) μ :=
  ((joint_int hm hf).bdd_mul ht.aestronglyMeasurable ⟨_,hb⟩).integral_prod_left

theorem unit_average_compare [IsProbabilityMeasure μ]
    (hm : Measurable (Function.uncurry R₁)) (hf : ∀ x, Density (R₁ x))
    (hm' : Measurable (Function.uncurry R₂)) (hf' : ∀ x, Density (R₂ x))
    (ht : Measurable T₄) (hb : ∀ p, ‖T₄ p‖ ≤ 1)
    (he : Expected μ (fun x => velocityL1 (R₁ x) (R₂ x)) ε) :
    |(∫ x, ∫ v, T₄ (x,v) * R₁ x v ∂volume ∂μ) -
      ∫ x, ∫ v, T₄ (x,v) * R₂ x v ∂volume ∂μ| ≤ ε := by
  rw [← integral_sub (unit_average_int hm hf ht hb) (unit_average_int hm' hf' ht hb),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le he.integrable ?_).trans he.le
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact unit_average_diff (hf x) (hf' x) (ht.comp (measurable_const.prodMk measurable_id))
    (fun _ => hb _)

theorem mean_triangle (hf : ∀ x, Density (R₁ x)) (hg : ∀ x, Density (R₂ x))
    {R₃ : Ω → Velocity → ℝ} (hh : ∀ x, Density (R₃ x)) (hm : Measurable (Function.uncurry R₁))
    (hm' : Measurable (Function.uncurry R₂))
    (he : Expected μ (fun x => velocityL1 (R₁ x) (R₃ x)) ε)
    (he' : Expected μ (fun x => velocityL1 (R₂ x) (R₃ x)) ε) :
    Expected μ (fun x => velocityL1 (R₁ x) (R₂ x)) (ε+ε) := by
  refine (he.add he').mono ((hm.sub hm').abs.stronglyMeasurable.integral_prod_right'.measurable)
    (fun _ => velocityL1_nonneg _ _) fun x => ?_
  rw [velocityL1,velocityL1,velocityL1,← integral_add
    ((hf x).integrable.sub' (hh x).integrable).abs ((hg x).integrable.sub' (hh x).integrable).abs]
  refine integral_mono ((hf x).integrable.sub' (hg x).integrable).abs
    (((hf x).integrable.sub' (hh x).integrable).abs.add''
      ((hg x).integrable.sub' (hh x).integrable).abs) fun v => ?_
  rw [abs_sub_comm (R₂ x v)]
  exact abs_sub_le _ _ _

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
