import FengWangKac.BoltzmannHSLwrMoments
import FengWangKac.BoltzmannPairLimitReverse

/-! # Testing a two-particle hierarchy limit against pair statistics -/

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

open Continuation Continuation.PairLimit Continuation.Viscosity
variable {u₁ : ℝ → Velocity → ℝ} {f₁ : Velocity → ℝ}
variable {P₁ : Scheme b γ f₀} {ρ : ℕ → ℕ}

theorem Limit.mean (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z) (ht : 0 ≤ t)
    {J : Pair → ℝ} (hj : Test J M) :
    Tendsto (fun n => PairLimit.mean (Z (φ n) t) J) atTop
      (𝓝 (1/2 * expect (U 2 t) (Comparison.read J))) := by
  have hh := Comparison.read_test hj
  have hl := (hu.converges hz 2 ht).test hh.measurable
    (fun V => (Real.norm_eq_abs _).trans_le (hh.bound V))
  refine (hl.const_mul (1/2:ℝ)).congr' ?_
  filter_upwards [large hu.strict 2] with n hn
  rw [Comparison.marginal_mean hn.1 (hz.symmetric hn.1 ht) hz.density
    (hz.entropy _ hn.1 t ht) hj,expect,block,dif_pos hn.1]
  simp_rw [mul_comm (Comparison.read J _)]

/-- Pair factorization is sufficient. Only strong cluster points are tested,
and no convergence rate or uniformity in the test function is assumed. -/
theorem Chain.pair (hz : Chain b γ f₀ I Z) (h : Integrable (fun v => ‖v‖^2 * f₀ v))
    (ht : 0 ≤ t) (hm : (∫ v, u₁ t v) = 1)
    (hf : ∀ φ U, Limit Z φ U → U 2 t =ᵐ[volume] tensorDensity (u₁ t)) :
    PairConvergence Z u₁ t := by
  intro J M hj
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ι,_,hι⟩ := strictMono_subseq_of_tendsto_atTop hφ
  obtain ⟨ψ,_,U,hu⟩ := hz.compact h hι
  refine ⟨ι ∘ ψ,?_⟩
  have he : expect (U 2 t) (Comparison.read J) = ∫ p, product (u₁ t) (u₁ t) p * J p := by
    rw [← Comparison.read_tensor hm]
    refine integral_congr_ae ?_
    filter_upwards [hf _ U hu] with V hV
    rw [hV,mul_comm]
  rw [← he]
  exact hu.mean hz ht hj

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
