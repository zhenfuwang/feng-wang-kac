import FengWangKac.BoltzmannHSLxcSecond

/-! # Characterizing the blurred law by its mass, momentum and energy -/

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

theorem SecondLaw.polynomial_mean (hf : SecondLaw f₁) (c : ℝ) (z : Velocity) (d : ℝ) :
    (∫ v, polynomial c z d v ∂velocityLaw f₁) = c + (∫ v, ⟪v,z⟫_ℝ * f₁ v) +
      d * ∫ v, ‖v‖^2 * f₁ v := by
  haveI := hf.density.probability
  have hi := hf.test (momentum_test z)
  have he := hf.test energy_test
  have hj : Integrable (fun v => c + ⟪v,z⟫_ℝ) (velocityLaw f₁) :=
    (integrable_const _).add hi
  unfold polynomial
  rw [integral_add hj (he.const_mul _),integral_add (integrable_const _) hi,integral_const,
    measureReal_univ_eq_one,one_smul,integral_const_mul,hf.density.law,hf.density.law]

theorem SecondLaw.blur_test (hf : SecondLaw f₁) (ha : 0 < a) (c : ℝ) (z : Velocity) (d : ℝ) :
    (∫ v, polynomial c z d v * blur a f₁ v) =
      ∫ w, ∫ v, polynomial (polynomial c z d w) (z+(2*d) • w) d v
        ∂velocityLaw f₁ ∂thermalLaw ha := by
  haveI := hf.density.probability
  have hg := hf.smooth ha
  have hi := hg.test (polynomial_test c z d)
  rw [blur_law hf.density ha] at hi
  rw [← hg.density.law,blur_law hf.density ha,integral_conv hi]
  exact integral_congr_ae (ae_of_all _ fun w => congrArg
    (fun H : Velocity → ℝ => ∫ v, H v ∂velocityLaw f₁) (polynomial_shift c z d w))

theorem SecondLaw.blur_eq (hf : SecondLaw f₁) (hg : SecondLaw g₁) (hs : SameMoments f₁ g₁)
    (ha : 0 < a) (he : Equilibrium (blur a f₁)) (he' : Equilibrium (blur a g₁)) :
    blur a f₁ = blur a g₁ := by
  have hc := blur_regular hf.density ha
  have hd := blur_regular hg.density ha
  have hp := blur_positive hf.density ha
  have hq := blur_positive hg.density ha
  obtain ⟨c,z,d,ht⟩ := Relaxation.comparison hc hp.pos he hd hq.pos he'
  have h := polynomial_test c z d
  refine identify hc hd hp.pos hq.pos ht.symm
    ((velocityLaw_integrable hp).mp ((hf.smooth ha).test h))
    ((velocityLaw_integrable hq).mp ((hg.smooth ha).test h)) ?_
  rw [hf.blur_test ha,hg.blur_test ha]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [hf.polynomial_mean,hg.polynomial_mean,hs.momentum,hs.energy]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
