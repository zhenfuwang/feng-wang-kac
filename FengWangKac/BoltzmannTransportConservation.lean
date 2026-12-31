import FengWangKac.BoltzmannTransportEnergy
import FengWangKac.BoltzmannTransportPairDrift

/-! # Conservation laws for the trajectories obtained from the hierarchy -/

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
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}

theorem Admissible.energy_limit (h : Admissible T a₄ J₀) (W : Dynamics b γ)
    (x : Velocity) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, flow (full b γ) (a₄ s) (energyTest x n).ψ)
      atTop (𝓝 0) := by
  have hi : Integrable (fun s => 8*((1+J₀ s)*ClassicalUpgrade.moment b)) (times T) :=
    (((integrable_const _).add h.total).mul_const _).const_mul _
  have hm : volume.restrict (Ioc (0:ℝ) t) ≤ times T :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  simp only [intervalIntegral.integral_of_le ht.1]
  have hb : ∀ n, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t),
      ‖flow (full b γ) (a₄ s) (energyTest x n).ψ‖ ≤ 8*((1+J₀ s)*ClassicalUpgrade.moment b) :=
    by
      intro n
      filter_upwards [ae_mono hm h.almost] with s hs
      exact hs.energy_flow W x n
  have hh : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t),
      Tendsto (fun n => flow (full b γ) (a₄ s) (energyTest x n).ψ) atTop (𝓝 0) := by
    filter_upwards [ae_mono hm h.almost] with s hs
    exact hs.energy_flow_limit W x
  have hl := tendsto_integral_of_dominated_convergence _
    (fun n => (h.meas_drift _ (energyTest x n).regular.meas).aestronglyMeasurable)
    (hi.mono_measure hm) hb hh
  simpa only [integral_zero] using hl

theorem Equation.conserves (h : Equation b γ f T a₄) (W : Dynamics b γ)
    (hf : Density f) (hi : Integrable (fun v => ‖v‖^2*f v)) :
    ∀ᵐ t ∂times T, SameMoments (a₄ t) f := by
  obtain ⟨J,hJ⟩ := h.admissible
  filter_upwards [hJ.almost,h.weak,ae_restrict_mem measurableSet_Ioc] with t ht hh ht'
  have hx (x : Velocity) : (∫ v, ‖v-x‖^2 * a₄ t v) = ∫ v, ‖v-x‖^2*f v := by
    have hl := (centered_scalar hf hi x).add (hJ.energy_limit W x ⟨ht'.1.le,ht'.2⟩)
    rw [add_zero] at hl
    exact tendsto_nhds_unique
      ((centered_scalar ht.density ht.energy_integrable x).congr (fun n => hh (energyTest x n))) hl
  have he : (∫ v, ‖v‖^2*a₄ t v) = ∫ v, ‖v‖^2*f v := by simpa using hx 0
  refine ⟨ht.density.mass.trans hf.mass.symm,fun x => ?_,he⟩
  rw [centered_momentum ht.density ht.energy_integrable,centered_momentum hf hi,hx,he]

end Transport
end FengWangKac.Boltzmann
