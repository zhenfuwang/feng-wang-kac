import FengWangKac.BoltzmannHSLxwSlices

/-! # Integrated Fisher and fourth moment control on the limiting slices -/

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

/-- A single number bounds the squared Fisher constant and the fourth
moment, including the mass. -/
structure Slice (f : Velocity → ℝ) (M : ℝ) : Prop where
  density : Density f
  nonneg : 0 ≤ M
  fisher : FisherBound f (√M)
  fourth : Expected volume (fun v => bracket v^(2+(2:ℝ))*f v) M

theorem Control.slice (a : Control) (ha : a.cost ≤ M) : Slice a.f M := by
  have h₁ := a.site.level_le.trans ha
  have h₂ : a.J ≤ √M := le_sqrt_of_sq_le (by linarith)
  refine ⟨a.site.density,a.nonneg.trans ha,?_,a.site.moment,?_⟩
  · intro i Y hy hk
    exact (a.site.fisher i Y hy hk).trans (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _))
  unfold Control.cost siteCost at ha
  linarith [sq_nonneg a.J]

theorem closed_slice (hf : Density f)
    (ht : Tendsto (fun n => velocityL1 (A n).f f) atTop (𝓝 0))
    (hh : ∃ᶠ n in atTop, (A n).cost ≤ M) : Slice f M := by
  obtain ⟨φ,hφ,hb⟩ := extraction_of_frequently_atTop hh
  have hs (n) := (A (φ n)).slice (hb n)
  have hp := (hs 0).nonneg
  have ht' : Tendsto (fun n => velocityL1 (A (φ n)).f f) atTop (𝓝 0) :=
    ht.comp hφ.tendsto_atTop
  have hc : Marginal.Converges (fun n => tensorDensity (N := 1) (A (φ n)).f)
      (tensorDensity f) (√M) := by
    refine ⟨.of_forall (fun n => one_law (hs n).density (sqrt_nonneg _) (hs n).fisher),
      tensorDensity_integrable hf.integrable,?_⟩
    simpa only [one_variation] using ht'
  obtain ⟨ψ,hψ,ha⟩ := extract_ae (fun n => (hs n).density.integrable) hf.integrable ht'
  exact ⟨hf,hp,hc.closed.fisher, expected_limit (fun n => (hs (ψ n)).fourth)
    (fun _ _ => (A _).site.moment_nonneg _)
    (ha.mono fun _ h => h.const_mul _)⟩

end Transport
end FengWangKac.Boltzmann
