import FengWangKac.BoltzmannHSLwyCauchy

/-! # Predictive convergence to a measurable random probability density -/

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

theorem mass_one_limit {seq : ℕ → Velocity → ℝ} (hs : ∀ n, Density (seq n))
    (hf : Integrable f₁)
    (ht : Tendsto (fun n => velocityL1 (seq n) f₁) atTop (𝓝 0)) : (∫ v, f₁ v) = 1 := by
  refine (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))) |> sub_eq_zero.mp
  refine ge_of_tendsto' ht fun n => ?_
  rw [abs_sub_comm,← (hs n).mass,← integral_sub (hs n).integrable hf]
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := volume) (fun v => seq n v - f₁ v)

theorem forecast_positive_limit (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) :
    ∃ f : (ℕ → Velocity) → Velocity → ℝ,
      Measurable (Function.uncurry f) ∧ (∀ x v, 0 ≤ f x v) ∧
      Integrable (Function.uncurry f) (S.μ.prod volume) ∧
      Tendsto (fun n => ∫ p, |forecast B n p - f p.1 p.2| ∂S.μ.prod volume) atTop (𝓝 0) := by
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete (forecast_cauchy S B)
  let f x v := max 0 (Y (x,v))
  have hm : Measurable (Function.uncurry f) :=
    measurable_const.max (Lp.stronglyMeasurable Y).measurable
  have hi : Integrable (Function.uncurry f) (S.μ.prod volume) :=
    (L1.integrable_coeFn Y).norm.mono' hm.aestronglyMeasurable
      (ae_of_all _ fun p => by
        change ‖max 0 (Y p)‖ ≤ ‖Y p‖
        rw [Real.norm_of_nonneg (le_max_left _ _),Real.norm_eq_abs]
        exact max_le (abs_nonneg _) (le_abs_self _))
  refine ⟨f,hm,fun _ _ => le_max_left _ _,hi,?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hY
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hY
  rw [prediction_dist]
  refine integral_mono ((forecast_int S B n).sub' hi).abs
    ((forecast_int S B n).sub' (L1.integrable_coeFn Y)).abs fun p => ?_
  change |forecast B n p - max 0 (Y p)| ≤ |forecast B n p - Y p|
  rcases le_total 0 (Y p) with hp|hp
  · rw [max_eq_right hp]
  rw [max_eq_left hp,sub_zero,abs_of_nonneg (forecast_nonneg B n p)]
  linarith only [hp,le_abs_self (forecast B n p - Y p)]

theorem forecast_density_limit (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) :
    ∃ f : (ℕ → Velocity) → Velocity → ℝ, Measurable (Function.uncurry f) ∧
      (∀ x, Density (f x)) ∧
      Tendsto (fun n => ∫ p, |forecast B n p - f p.1 p.2| ∂S.μ.prod volume) atTop (𝓝 0) := by
  obtain ⟨f,hm,hp,hi,ht⟩ := forecast_positive_limit S B
  obtain ⟨φ,_,hφ⟩ := extract_sections (S₁ := predict B) (forecast_int S B) hi ht
  have he : ∀ᵐ x ∂S.μ, normalized f x = f x := by
    filter_upwards [hi.prod_right_ae,hφ] with x hx hh
    have hd : rowMass f x = 1 := mass_one_limit
      (seq := fun n => predict B (φ n) x) (fun _ => predict_density B _ x) hx hh
    funext v
    simp only [normalized,hd,if_pos one_pos,inv_one,one_mul]
  refine ⟨normalized f,normalized_meas hm,normalized_probability hm hp,ht.congr' ?_⟩
  refine Eventually.of_forall fun n => integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p h
  rw [show normalized f p.1 = f p.1 from h]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
