import FengWangKac.BoltzmannHSLxcDefect

/-! # Finite-energy velocity laws and their Gaussian convolutions -/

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

open scoped Convolution

structure SecondLaw (f : Velocity → ℝ) : Prop where
  density : Density f
  energy : Integrable (fun v => ‖v‖^2 * f v)

theorem Site.second (hg : Site g₁ I δ) (hδ : 0 < δ) : SecondLaw g₁ :=
  ⟨hg.density,hg.test hδ energy_test⟩

theorem SecondLaw.totals (hf : SecondLaw f₁) :
    Packets.Totals f₁ 1 (bulk f₁) (LongTime.kinetic f₁) :=
  ⟨hf.density.integrable,hf.energy,hf.density.mass,rfl,rfl⟩

theorem SecondLaw.thermal (hT : 0 < T₀) (w : Velocity) : SecondLaw (thermal T₀ w) :=
  ⟨⟨(continuous_thermal _ _).measurable,fun _ => ((thermal_density hT w).pos _).le,
    (thermal_density hT w).integrable,(thermal_density hT w).mass⟩,
    (Packets.thermal_totals hT w).energyInt⟩

theorem SecondLaw.integrable (hf : SecondLaw f₁) :
    Integrable (fun v => bracket v^2) (velocityLaw f₁) := by
  rw [velocityLaw,integrable_withDensity_iff_integrable_smul'
    hf.density.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (hf.density.integrable.add'' hf.energy).congr (ae_of_all _ fun v => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf.density.nonneg v),smul_eq_mul,bracket_sq]
  ring

theorem SecondLaw.test (hf : SecondLaw f₁) (hp : QuadraticTest j₁ K) :
    Integrable j₁ (velocityLaw f₁) := by
  refine (hf.integrable.const_mul K).mono' hp.measurable.aestronglyMeasurable ?_
  exact ae_of_all _ fun v => (hp.bound v).trans_eq (by rw [bracket_sq]; rfl)

theorem blur_law (hf : Density f₁) (ha : 0 < a) :
    velocityLaw (blur a f₁) = thermalLaw ha ∗ velocityLaw f₁ := by
  haveI := hf.probability
  rw [Measure.conv_comm]
  exact smear_law ha

theorem blur_positive (hf : Density f₁) (ha : 0 < a) : PositiveDensity (blur a f₁) := by
  haveI := hf.probability
  exact smear_density ha _

theorem blur_regular (hf : Density f₁) (ha : 0 < a) : Continuous (blur a f₁) := by
  haveI := hf.probability
  exact smear_continuous ha

theorem SecondLaw.smooth (hf : SecondLaw f₁) (ha : 0 < a) : SecondLaw (blur a f₁) := by
  haveI := hf.density.probability
  have hg := SecondLaw.thermal ha 0
  have hi : Integrable (fun p : Pair => 4 * (bracket p.1^2 * bracket p.2^2))
      ((thermalLaw ha).prod (velocityLaw f₁)) := (hg.integrable.mul_prod hf.integrable).const_mul _
  have hj : Integrable (fun p : Pair => ‖p.1 + p.2‖^2)
      ((thermalLaw ha).prod (velocityLaw f₁)) := by
    refine hi.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),bracket_sq,bracket_sq]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p.1 p.2) 2,
      sq_nonneg (‖p.1‖-‖p.2‖),sq_nonneg ‖p.1‖,sq_nonneg ‖p.2‖,
      mul_nonneg (sq_nonneg ‖p.1‖) (sq_nonneg ‖p.2‖)]
  have hk : Integrable (fun v => ‖v‖^2) (velocityLaw (blur a f₁)) := by
    rw [blur_law hf.density ha,Measure.conv,integrable_map_measure (by fun_prop) (by fun_prop)]
    exact hj
  have hh := blur_positive hf.density ha
  exact ⟨⟨(blur_regular hf.density ha).measurable,fun _ => (hh.pos _).le,
    hh.integrable,hh.mass⟩,(velocityLaw_integrable hh).mp hk⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
