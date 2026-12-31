import FengWangKac.BoltzmannHSLwuDefs

/-! # Ordered projections of an exchangeable family of densities -/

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

def blockLaw (F : Configuration n → ℝ) : Measure (Configuration n) :=
  volume.withDensity (fun V => ENNReal.ofReal (F V))

theorem FisherLaw.prob (hf : FisherLaw F I) : IsProbabilityMeasure (blockLaw F) := by
  constructor
  rw [blockLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable hf.nonneg,hf.mass,ENNReal.ofReal_one]

theorem FisherLaw.integral (hf : FisherLaw F I) (G : Configuration n → ℝ) :
    (∫ V, G V ∂blockLaw F) = expect F G := by
  rw [blockLaw,integral_withDensity_eq_integral_toReal_smul₀
    hf.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hf.nonneg] with V hv
  rw [ENNReal.toReal_ofReal hv,smul_eq_mul,mul_comm]

theorem prob_ext {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ g : Ω → ℝ, Measurable g → (∀ x, ‖g x‖ ≤ 1) → (∫ x, g x ∂μ) = ∫ x, g x ∂ν) :
    μ = ν := by
  ext s hs
  have he := h (s.indicator fun _ => 1) (measurable_const.indicator hs) (fun x => by
    simp only [Set.indicator]
    split <;> simp)
  rw [integral_indicator hs,integral_indicator hs,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s)).mp he

theorem Consistent.select (h : Consistent A₁ I) (ι : Fin k ↪ Fin n) :
    MeasurePreserving (Marginal.select ι) (blockLaw (A₁ n)) (blockLaw (A₁ k)) := by
  have hm := (select_regular ι).continuous.measurable
  haveI := (h.law n).prob
  haveI := (h.law k).prob
  haveI := Measure.isProbabilityMeasure_map hm.aemeasurable (μ := blockLaw (A₁ n))
  refine ⟨hm,prob_ext fun g hg hb => ?_⟩
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,(h.law n).integral,(h.law k).integral]
  exact h.consistent ι g hg hb

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
