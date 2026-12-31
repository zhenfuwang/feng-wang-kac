import FengWangKac.BoltzmannHSLxbLimit

/-! # Stability of the unweighted collision defect, including on vacuum -/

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

open Continuation
variable {seq : ℕ → Velocity → ℝ}
variable {T₀ M₀ : ℝ} {w₀ : Velocity} {J₀ : ℕ → ℝ}

open Relaxation

theorem site_discrepancy_int (hg : Density g₁) : Integrable (discrepancy g₁) events := by
  have hm : Integrable (Relaxation.mass g₁) events := hg.pair_int.comp_fst surface
  exact ((reversal_preserving.integrable_comp_of_integrable hm).sub hm).abs

theorem site_defect_distance (hf : Density f₁) (hg : Density g₁) :
    |defect f₁ - defect g₁| ≤ (4 * surface.real univ) * velocityL1 f₁ g₁ := by
  let D := fun x => |Relaxation.mass f₁ x - Relaxation.mass g₁ x|
  have hh := PairLimit.pair_distance hf hg
  have hi : Integrable D events := hh.integrable.comp_fst surface
  have hm : (∫ x, D x ∂events) ≤ surface.real univ * (2 * velocityL1 f₁ g₁) :=
    (integral_fun_fst (μ := (volume : Measure Pair)) (ν := surface)
      (fun p => |product f₁ f₁ p - product g₁ g₁ p|)).trans_le
      (mul_le_mul_of_nonneg_left hh.le measureReal_nonneg)
  have hj : Integrable (fun x => D (reversal x)) events :=
    reversal_preserving.integrable_comp_of_integrable hi
  rw [defect,defect,← integral_sub (site_discrepancy_int hf) (site_discrepancy_int hg),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hj.add'' hi) ?_).trans ?_
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  rw [integral_add hj hi,integral_preserving reversal_preserving hi.aestronglyMeasurable]
  linarith only [hm]

theorem site_defect_limit (hg : ∀ n, Density (seq n)) (hf : Density f₁)
    (ht : Tendsto (fun n => velocityL1 (seq n) f₁) atTop (𝓝 0)) :
    Tendsto (fun n => defect (seq n)) atTop (𝓝 (defect f₁)) := by
  have hh := ht.const_mul (4 * surface.real univ)
  rw [mul_zero] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact site_defect_distance (hg n) hf) hh

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
