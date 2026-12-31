import FengWangKac.BoltzmannHSLxaSite

/-! # Sublinear estimates for the velocity entropy integrand -/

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

def siteWeight (g : Velocity → ℝ) (δ : ℝ) (v : Velocity) :=
  g v * √(g v) + bracket v^(2+δ) * g v

theorem Site.weight_nonneg (hg : Site g₁ I δ) (v : Velocity) :
    0 ≤ siteWeight g₁ δ v :=
  add_nonneg (mul_nonneg (hg.density.nonneg _) (sqrt_nonneg _)) (hg.moment_nonneg v)

private theorem power_price {x Q : ℝ} (hx : 0 ≤ x) (hQ : 0 < Q) :
    x * √x ≤ Q*x + (Q^3)⁻¹ * x^3 := by
  rcases le_total (√x) Q with h|h
  · rw [mul_comm x]
    exact (mul_le_mul_of_nonneg_right h hx).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [le_inv_mul_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ.le h 3)
    (show 0 ≤ x * √x by positivity)).trans_eq ?_
  calc
    _ = x * (√x ^ 2)^2 := by ring
    _ = _ := by rw [sq_sqrt hx]; ring

theorem site_budget : ∃ M : ℝ, 0 < M ∧ ∀ (g : Velocity → ℝ) (I δ : ℝ), Site g I δ →
    Expected volume (siteWeight g δ) (M * siteCost g I δ) := by
  obtain ⟨M,hM,hm⟩ := one_cubic
  refine ⟨M+2,by positivity,fun g I δ hg => ?_⟩
  let Q := 1+I^2
  have hQ : 0 < Q := by unfold Q; positivity
  have h₁ : Expected volume g 1 := ⟨hg.density.integrable,hg.density.mass.le⟩
  have h₂ := hm g I hg.density hg.level hg.fisher
  have h₃ : Expected volume (fun v => g v * √(g v)) (Q + M) := by
    have hl := ((h₁.scale hQ.le).add (h₂.scale (show 0 ≤ (Q^3)⁻¹ by positivity)))
    have hh : (Q^3)⁻¹ * (M*(1+I^2)^3) = M := by
      change (Q^3)⁻¹ * (M*Q^3) = M
      rw [mul_comm M,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    rw [mul_one,hh] at hl
    exact hl.mono (hg.density.measurable.mul hg.density.measurable.sqrt)
      (fun v => mul_nonneg (hg.density.nonneg v) (sqrt_nonneg _))
      fun v => power_price (hg.density.nonneg v) hQ
  refine (h₃.add hg.moment_le).trans ?_
  have hl : Q ≤ siteCost g I δ := hg.level_le
  linarith only [hl,le_mul_of_one_le_right hM hg.one_le]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
