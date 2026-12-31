import FengWangKac.BoltzmannTransportGap

/-! # From deterministic uniqueness to uniform entropic chaos -/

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

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}

open LongTime

/-- Agreement is required only almost everywhere, both in time and in
velocity. No uniqueness of the infinite particle hierarchy is assumed. -/
def Determines (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ T > 0, ∀ g, Equation b γ f T g → ∀ᵐ t ∂times T, g t =ᵐ[volume] u t

theorem from_limit (h : Marginal.Limit Z φ U) (hz : Chain b γ f I Z)
    (hi : Integrable (fun v => ‖v‖^4 * f v)) (hf : Density f)
    (hl : S.Limit σ u₀) (hb : First b) (ht : 0 < T)
    (hd : ¬ U k T =ᵐ[volume] tensorDensity (u₀ T)) :
    ∃ g, Equation b γ f T g ∧ ¬ (∀ᵐ t ∂times T, g t =ᵐ[volume] u₀ t) := by
  obtain ⟨B⟩ := build_mixture (h.hierarchy hz) hb S.soft S.base (fun _ hc => hc.deFinetti)
  exact witness B hf hl ht (budget_of_limit h hz hi T) hd

theorem Determines.tensor (hu : Determines b γ f u₀) (hl : S.Limit σ u₀)
    (hf : Appendix.Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (h : Marginal.Limit (particles hf.slice hb.folded hγ) φ U)
    (ht : 0 < T) (k : ℕ) :
    U k T =ᵐ[volume] tensorDensity (u₀ T) := by
  by_contra he
  have hz := chain hf.slice hb hν hγ hg hd
  obtain ⟨g,hg',hd'⟩ := from_limit h hz (Marginal.fourth_int hf.slice.density hf.slice.bounds)
    ⟨hf.slice.continuous.measurable,fun v => (hf.slice.density.pos v).le,
      hf.slice.density.integrable,hf.slice.density.mass⟩ hl (first_of_power hb hν) ht he
  exact hd' (hu T ht g hg')

theorem Determines.chaos (hu : Determines b γ f u₀) (hl : S.Limit σ u₀)
    (hf : Appendix.Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) : UniformChaos (particles hf.slice hb.folded hγ) u₀ := by
  apply (iff_factorization hl hf hb hν hγ hg hd).mpr
  intro φ U h
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hu.tensor hl hf hb hν hγ hg hd h (mem_Ioi.mp ht) 2

end Transport
end FengWangKac.Boltzmann
