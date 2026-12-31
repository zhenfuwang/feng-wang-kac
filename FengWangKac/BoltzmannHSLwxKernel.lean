import FengWangKac.BoltzmannHSLwwFisher

/-! # Normalizing the conditional density on every observed configuration -/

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

def defaultLaw : Velocity → ℝ := thermal 1 0

theorem defaultDensity : Density defaultLaw :=
  ⟨(continuous_thermal _ _).measurable,fun _ => ((thermal_density one_pos _).pos _).le,
    (thermal_density one_pos _).integrable,(thermal_density one_pos _).mass⟩

def rowMass (q : Ω → Velocity → ℝ) (x : Ω) := ∫ v, q x v

def normalized (q : Ω → Velocity → ℝ) (x : Ω) (v : Velocity) :=
  if 0 < rowMass q x then (rowMass q x)⁻¹ * q x v else defaultLaw v

theorem rowMass_meas (hm : Measurable (Function.uncurry R₁)) : Measurable (rowMass R₁) :=
  hm.stronglyMeasurable.integral_prod_right'.measurable

theorem normalized_meas (hm : Measurable (Function.uncurry R₁)) :
    Measurable (Function.uncurry (normalized R₁)) :=
  Measurable.ite (measurableSet_lt measurable_const ((rowMass_meas hm).comp measurable_fst))
    (((rowMass_meas hm).comp measurable_fst).inv.mul hm)
    (defaultDensity.measurable.comp measurable_snd)

theorem normalized_probability (hm : Measurable (Function.uncurry R₁))
    (hn : ∀ x v, 0 ≤ R₁ x v) (x : Ω) : Density (normalized R₁ x) := by
  unfold normalized
  by_cases hp : 0 < rowMass R₁ x
  · have hi : Integrable (R₁ x) := Integrable.of_integral_ne_zero hp.ne'
    simp only [if_pos hp]
    refine ⟨measurable_const.mul (hm.comp (measurable_const.prodMk measurable_id)),
      fun v => mul_nonneg (inv_nonneg.mpr hp.le) (hn x v),hi.const_mul _,?_⟩
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hp.ne'
  simpa only [normalized,if_neg hp] using defaultDensity

omit [MeasurableSpace Ω] in
theorem normalized_mul {x₀ : Ω} (hi : Integrable (R₁ x₀)) (hn : ∀ v, 0 ≤ R₁ x₀ v) :
    ∀ᵐ v ∂volume, normalized R₁ x₀ v * rowMass R₁ x₀ = R₁ x₀ v := by
  have hp : 0 ≤ rowMass R₁ x₀ := integral_nonneg hn
  rcases hp.eq_or_lt with he | hp
  · have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp he.symm
    filter_upwards [hz] with v hv
    rw [← he,mul_zero,hv]
    rfl
  exact ae_of_all _ fun v => by
    rw [normalized,if_pos hp,mul_comm _ (rowMass _ _),← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
