import FengWangKac.BoltzmannHSLxsMoment

/-! # Joint projection of the observables, drifts, and their cost -/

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

def allowance (I M : ℝ) := 1 + I^2 + 2*(1+M)

theorem lift_controls (μ₁ : DeFinetti A₁ I)
    (he : Expected volume (fun V => quartic V * A₁ 1 V) M) :
    ∃ c : Sample → ℝ, Expected μ₁.μ c (allowance I M) ∧
      ∀ᵐ ω ∂μ₁.μ, ∃ a : Control, μ₁.f ω = a.f ∧ a.cost ≤ c ω := by
  obtain ⟨J,_,hJ,hf⟩ := μ₁.fisher
  obtain ⟨hm,hi⟩ := quartic_exchange μ₁ he
  have h₁ := Expected.const μ₁.μ 1
  refine ⟨_,(h₁.add hJ).add ((h₁.add hm).scale zero_le_two),?_⟩
  filter_upwards [hf,hi] with ω hω hω'
  have hs := bracket_expect (μ₁.density ω) hω'
  exact ⟨⟨μ₁.f ω,J ω,μ₁.density ω,hω.1,hω.2,hs.integrable⟩,rfl,
    add_le_add le_rfl hs.le⟩

theorem mixed_int (μ₁ : DeFinetti A₁ I) (W : Dynamics b γ) (P : Fin k → Observable) :
    Integrable (fun ω => push b γ P (μ₁.f ω)) μ₁.μ := by
  apply integrable_pi_iff.mpr
  intro i
  exact (integrable_norm_iff (flow_measurable μ₁ _ (P i).regular.meas).aestronglyMeasurable).mp
    (mixed_flow (P i).regular.toProbe μ₁ W.moment W.soft).integrable

end Transport
end FengWangKac.Boltzmann
