import FengWangKac.BoltzmannHSLwyLimit

/-! # The limiting random density inherits the predictive Fisher bound -/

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

/-- The square root of the random cost is the constant for the absolute
Fisher test. It is square integrable with the original information budget. -/
theorem MeanCost.sqrt_fisher (hc : MeanCost μ R₁ K) :
    ∃ J : Ω → ℝ, Measurable J ∧ Expected μ (fun x => J x ^ 2) K ∧
      ∀ᵐ x ∂μ, 0 ≤ J x ∧ ParticleFisherBound (tensorDensity (N := 1) (R₁ x)) (J x) := by
  obtain ⟨J,hJ,he,hb⟩ := hc
  have ha : (fun x => √(J x)^2) =ᵐ[μ] J := hb.mono fun _ hx => sq_sqrt hx.1
  exact ⟨fun x => √(J x),hJ.sqrt,
    ⟨he.integrable.congr ha.symm,(integral_congr_ae ha).trans_le he.le⟩,
    hb.mono fun _ hx => ⟨sqrt_nonneg _,hx.2.fisher hx.1⟩⟩

structure Directs (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (f : (ℕ → Velocity) → Velocity → ℝ) : Prop where
  joint : Measurable (Function.uncurry f)
  density : ∀ x, Density (f x)
  strong : Tendsto (fun n => ∫ p, |forecast B n p - f p.1 p.2| ∂S.μ.prod volume)
    atTop (𝓝 0)

theorem directs (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n) : ∃ f, Directs S B f := by
  obtain ⟨f,hm,hf,ht⟩ := forecast_density_limit S B
  exact ⟨f,hm,hf,ht⟩

theorem Directs.cost (hd : Directs S B f₂) : MeanCost S.μ f₂ (I^2) :=
  MeanCost.closed (S₁ := predict B) (forecast_int S B) (joint_int hd.joint hd.density)
    hd.strong (predict_cost S B)

theorem Directs.tail (hd : Directs S B f₂) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      Expected S.μ (fun x => velocityL1 (predict B n x) (f₂ x)) ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.strong.eventually (gt_mem_nhds hε))
  refine ⟨N,fun n hn => ?_⟩
  have hi := ((forecast_int S B n).sub' (joint_int (μ := S.μ) hd.joint hd.density)).abs
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans_le (hN n hn).le⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
