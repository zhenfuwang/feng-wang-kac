import FengWangKac.BoltzmannHSLxvExtract

/-! # Simultaneous almost-everywhere convergence of all countably many observations -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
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

theorem Selection.readings (h : Selection b γ f P₁ T u K L a₂)
    (W : Dynamics b γ) (hT : 0 ≤ T) (hL : 0 < L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ t ∂times T, ∀ i,
      CauchySeq (fun n => scalar (P₁ i).ψ (a₂ (φ n) t).f) := by
  obtain ⟨φ,hφ,hc⟩ := h.diagonal W hT hL
  refine ⟨φ,hφ,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,h.vanish hT] with t ht hx
  intro i
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (hc t ⟨ht.1.le,ht.2⟩ i)
  have hh := hz.sub ((hx i).comp hφ.tendsto_atTop)
  simp only [Function.comp_apply,sub_sub_cancel] at hh
  exact hh.cauchySeq

end Transport
end FengWangKac.Boltzmann
