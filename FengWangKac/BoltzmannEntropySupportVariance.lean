import FengWangKac.BoltzmannEntropySupportOrder

/-! # Second moment of a sum of independent centered observations -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace EntropySupport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Transport Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}
variable {x₂ y₂ z₂ : State n} {V : Configuration n} {D₁ : Set (Configuration n)}
variable {F₂ G₂ H₂ : Configuration n → ℝ} {E₀ : Set Velocity}
variable {ℓ : ℝ} {ξ : Velocity → ℝ}

open Finset

theorem cross_zero (hf : PositiveDensity f) (hi : Integrable (fun v => ξ v*f v))
    (hz : (∫ v, ξ v*f v) = 0) {i j : Fin n} (hij : i ≠ j) :
    Integrable (fun V => ξ (V i)*ξ (V j)*tensorDensity f V) ∧
      (∫ V, ξ (V i)*ξ (V j)*tensorDensity f V) = 0 := by
  let p := fun k : Fin n => fun v => (if k = i then ξ v else 1) *
    (if k = j then ξ v else 1) * f v
  have hp (k : Fin n) : Integrable (p k) := by
    by_cases h : k = i
    · simpa [p,h,hij] using hi
    by_cases h' : k = j
    · simpa [p,h',hij.symm] using hi
    simpa [p,h,h'] using hf.integrable
  have he (V : Configuration n) : ξ (V i)*ξ (V j)*tensorDensity f V = ∏ k, p k (V k) := by
    simp only [p,tensorDensity,prod_mul_distrib]
    simp
  simp_rw [he]
  refine ⟨Integrable.fintype_prod (μ := fun _ : Fin n => volume) hp,?_⟩
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => Velocity) p]
  exact prod_eq_zero (mem_univ i) (by simpa [p,hij] using hz)

theorem diagonal_cost (hf : PositiveDensity f) (hi : Integrable (fun v => ξ v*f v))
    (hz : (∫ v, ξ v*f v) = 0) (hq : Integrable (fun v => (ξ v)^2*f v)) (i j : Fin n) :
    Expected volume (fun V => ξ (V i)*ξ (V j)*tensorDensity f V)
      (if j = i then (∫ v, (ξ v)^2*f v) else 0) := by
  by_cases h : j = i
  · subst j
    obtain ⟨h₁,h₂⟩ := tensorDensity_coordinate hf.integrable hf.mass hq i
    simpa only [sq,if_true] using
      (show Expected volume (fun V => (ξ (V i))^2*tensorDensity f V)
        (∫ v, (ξ v)^2*f v) from ⟨h₁,h₂.le⟩)
  rw [if_neg h]
  obtain ⟨h₁,h₂⟩ := cross_zero hf hi hz (Ne.symm h)
  exact ⟨h₁,h₂.le⟩

theorem centered_sum (hf : PositiveDensity f) (hi : Integrable (fun v => ξ v*f v))
    (hz : (∫ v, ξ v*f v) = 0) (hq : Integrable (fun v => (ξ v)^2*f v)) (n : ℕ) :
    Expected volume (fun V : Configuration n => (sampleSum ξ V)^2*tensorDensity f V)
      (n * (∫ v, (ξ v)^2*f v)) := by
  have he := Expected.sum Finset.univ (fun i (_ : (i : Fin n) ∈ Finset.univ) =>
    Expected.sum Finset.univ (fun j _ => diagonal_cost hf hi hz hq i j))
  have hh (V : Configuration n) :
      (sampleSum ξ V)^2*tensorDensity f V =
        ∑ i, ∑ j, ξ (V i)*ξ (V j)*tensorDensity f V := by
    rw [Finset.sum_comm]
    simp only [sampleSum,sq,Finset.sum_mul,Finset.mul_sum]
  simp_rw [hh]
  simpa using he

end EntropySupport
end FengWangKac.Boltzmann
