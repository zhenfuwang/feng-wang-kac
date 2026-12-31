import FengWangKac.BoltzmannHSLwzAverages

/-! # Tensorized tests and the one-coordinate replacement inequality -/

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

def tensorTest (f : Velocity → ℝ) (H : Configuration k → ℝ) :=
  ∫ W, H W * tensorDensity f W

def remove (f : Velocity → ℝ) (H : Configuration (k+1) → ℝ) (W : Configuration k) :=
  ∫ v, H (insertVelocity 0 v W) * f v

theorem remove_meas (hf : Density f₁) (hm : Measurable F₁) :
    Measurable (remove f₁ F₁) :=
  ((row_meas hm).mul (hf.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem remove_bound (hf : Density f₁) (hb : ∀ V, ‖F₁ V‖ ≤ 1) (W : Configuration k) :
    ‖remove f₁ F₁ W‖ ≤ 1 :=
  unit_average hf (g₁ := fun v => F₁ (insertVelocity 0 v W)) (fun _ => hb _)

theorem tensorTest_step (hf : Density f₁) (hm : Measurable F₁) (hb : ∀ V, ‖F₁ V‖ ≤ 1) :
    tensorTest f₁ F₁ = tensorTest f₁ (remove f₁ F₁) := by
  have hi := (tensorDensity_integrable hf.integrable).bdd_mul hm.aestronglyMeasurable ⟨_,hb⟩
  rw [tensorTest,← (separateFirst_preserving k).integral_comp']
  refine (integral_prod _ (row_int hi)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  change (∫ v, F₁ (insertVelocity 0 v W) * tensorDensity f₁ (insertVelocity 0 v W)) =
    remove f₁ F₁ W * tensorDensity f₁ W
  simp only [remove,tensorDensity_insertVelocity,← mul_assoc,integral_mul_const]

theorem tensorTest_empty (f : Velocity → ℝ) (H : Configuration 0 → ℝ)
    (W : Configuration 0) : tensorTest f H = H W := by
  have he : H = fun _ => H W := funext fun V => congrArg H (Subsingleton.elim _ _)
  rw [tensorTest,he,integral_const_mul,integral_tensorDensity,pow_zero,mul_one]

theorem tensorTest_bound (hf : Density f₁) (hb : ∀ V, ‖P₀ V‖ ≤ 1) :
    ‖tensorTest f₁ P₀‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le (tensorDensity_integrable hf.integrable) ?_).trans_eq
    (tensorDensity_mass_one hf.mass)
  filter_upwards with V
  rw [norm_mul,Real.norm_of_nonneg (tensorDensity_nonneg hf.nonneg V)]
  exact mul_le_of_le_one_left (tensorDensity_nonneg hf.nonneg V) (hb V)

theorem tensorTest_transfer (hf : Density f₁) (hm : Measurable P₀)
    (hm' : Measurable Q₀) (hb : ∀ V, ‖P₀ V‖ ≤ 1) (hb' : ∀ V, ‖Q₀ V‖ ≤ 1)
    (he : ∀ V, |P₀ V - Q₀ V| ≤ ε) :
    |tensorTest f₁ P₀ - tensorTest f₁ Q₀| ≤ ε := by
  have hi := tensorDensity_integrable (N := k) hf.integrable
  rw [tensorTest,tensorTest,← integral_sub (hi.bdd_mul hm.aestronglyMeasurable ⟨_,hb⟩)
    (hi.bdd_mul hm'.aestronglyMeasurable ⟨_,hb'⟩),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul ε) ?_).trans_eq ?_
  · filter_upwards with V
    rw [← sub_mul,norm_mul,Real.norm_of_nonneg (tensorDensity_nonneg hf.nonneg V),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (he V) (tensorDensity_nonneg hf.nonneg V)
  rw [integral_const_mul,tensorDensity_mass_one hf.mass,mul_one]

theorem tensorTest_compare (hf : Density f₁) (hg : Density g₁)
    (hm : Measurable P₀) (hb : ∀ V, ‖P₀ V‖ ≤ 1) :
    |tensorTest f₁ P₀ - tensorTest g₁ P₀| ≤ k * velocityL1 f₁ g₁ := by
  induction k with
  | zero =>
    rw [tensorTest_empty _ _ 0,tensorTest_empty _ _ 0,sub_self,abs_zero,Nat.cast_zero,zero_mul]
  | succ k ih =>
    rw [tensorTest_step hf hm hb,tensorTest_step hg hm hb,Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ (tensorTest g₁ (remove f₁ P₀)) _).trans
      (add_le_add (ih (remove_meas hf hm) (remove_bound hf hb)) ?_)
    refine tensorTest_transfer hg (remove_meas hf hm) (remove_meas hg hm) (remove_bound hf hb)
      (remove_bound hg hb) fun W => ?_
    exact unit_average_diff hf hg ((row_meas hm).comp (measurable_const.prodMk measurable_id))
      (fun _ => hb _)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
