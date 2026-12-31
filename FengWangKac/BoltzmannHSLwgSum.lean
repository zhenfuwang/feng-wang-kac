import FengWangKac.BoltzmannHSLwgBudget

/-! # Recombination of shell modes and integration on the sphere -/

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

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

variable {Ψ : Velocity → ℝ} {X₀ Y₀ : Fin 3 → SphereFunction}

variable {B : Configuration n} {ρ : ℝ} {k : Fin 3}

variable {Y : Displacement n}

def combine (i j : Fin n) (r : ℝ) (p : Displacement n → ℝ) : ℝ :=
  (∑ ℓ ∈ (Finset.univ.erase i).erase j, ∑ k, p (other ℓ k)) +
    (1/2:ℝ) * (∑ k, p (central k)) + 2 * (p outward + (r^2)⁻¹ * ∑ k, p (spin k))

theorem combine_div (i j : Fin n) (r : ℝ) (p : Displacement n → ℝ) (d : ℝ) :
    combine i j r (fun Y => p Y / d) = combine i j r p / d := by
  simp only [combine,← Finset.sum_div]
  ring

theorem combine_integral (i j : Fin n) (r : ℝ) {p : Displacement n → Direction → ℝ}
    (hi : ∀ Y, Integrable (p Y) surface) :
    combine i j r (fun Y => ∫ e, p Y e ∂surface) =
      ∫ e, combine i j r (fun Y => p Y e) ∂surface := by
  let A ℓ e := ∑ k, p (other ℓ k) e
  have hA (ℓ) : Integrable (A ℓ) surface :=
    integrable_finset_sum _ fun k _ => hi (other ℓ k)
  have hB : Integrable (fun e => ∑ k, p (central k) e) surface :=
    integrable_finset_sum _ fun k _ => hi (central k)
  have hC : Integrable (fun e => ∑ k, p (spin k) e) surface :=
    integrable_finset_sum _ fun k _ => hi (spin k)
  have hD : Integrable (fun e => (∑ ℓ ∈ (Finset.univ.erase i).erase j, A ℓ e) +
      (1/2:ℝ) * ∑ k, p (central k) e) surface :=
    (integrable_finset_sum _ fun ℓ _ => hA ℓ).add (hB.const_mul _)
  have hE : Integrable (fun e => p outward e + (r^2)⁻¹ * ∑ k, p (spin k) e) surface :=
    (hi outward).add (hC.const_mul _)
  unfold combine
  rw [integral_add hD (hE.const_mul _),integral_const_mul,integral_add (hi outward)
    (hC.const_mul _),integral_const_mul,integral_finset_sum _ (fun k _ => hi (spin k)),
    integral_add (integrable_finset_sum _ (fun ℓ _ => hA ℓ)) (hB.const_mul _),
    integral_const_mul,integral_finset_sum _ (fun k _ => hi (central k)),
    integral_finset_sum _ (fun ℓ _ => hA ℓ)]
  simp_rw [show ∀ ℓ, (∫ e, A ℓ e ∂surface) = ∑ k, ∫ e, p (other ℓ k) e ∂surface from fun ℓ =>
    integral_finset_sum _ (fun k _ => hi (other ℓ k))]

end ParticleFI
end FengWangKac.Boltzmann
