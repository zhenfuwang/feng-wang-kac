import FengWangKac.BoltzmannTransportMomentFlow

/-! # Propagation of a single even moment by the weak equation -/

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

def momentIntegral (b : Angular) (T : ℝ) (J : ℝ → ℝ) (n : ℕ) (M : ℝ) :=
  ∫ t, ‖(1+J t)*momentPrice b n M‖ ∂times T

theorem Admissible.moment_bound (h : Admissible T a₄ J₀) (W : Dynamics b γ)
    (hm : ∀ᵐ t ∂times T, EvenMoment (a₄ t) n M) (ht : t ∈ Icc 0 T) (j : ℕ) :
    (∫ s in (0:ℝ)..t, flow (full b γ) (a₄ s) (truncation n j).ψ) ≤
      momentIntegral b T J₀ n M := by
  have hi : Integrable (fun s => ‖(1+J₀ s)*momentPrice b n M‖) (times T) :=
    (((integrable_const _).add h.total).mul_const _).norm
  have hle : volume.restrict (Ioc (0:ℝ) t) ≤ times T :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  rw [intervalIntegral.integral_of_le ht.1]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mono_measure hle) ?_).trans
    (integral_mono_measure hle (ae_of_all _ fun _ => norm_nonneg _) hi)
  filter_upwards [ae_mono hle h.almost, ae_mono hle hm] with s hs hm'
  exact (hs.moment_flow W hm' j).trans (le_abs_self _)

theorem moment_fatou (hg : Density g) (h : ∀ j, scalar (truncation n j).ψ g ≤ K) :
    EvenMoment g (n+1) K := by
  refine expected_limit (V := fun j v => (truncation n j).ψ v * g v)
    (fun j => ⟨(truncation n j).int hg,h j⟩)
    (fun j v => mul_nonneg ((truncation n j).regular.range v).1 (hg.nonneg v))
    (ae_of_all _ fun v => (truncation_limit n v).mul_const _)

theorem Equation.moment_step (h : Equation b γ f T a₄) (W : Dynamics b γ)
    (hf : Density f) (hi : EvenMoment f (n+1) K)
    (hm : ∀ᵐ t ∂times T, EvenMoment (a₄ t) n M) :
    ∃ L, ∀ᵐ t ∂times T, EvenMoment (a₄ t) (n+1) L := by
  obtain ⟨J,hJ⟩ := h.admissible
  refine ⟨K + momentIntegral b T J n M,?_⟩
  filter_upwards [hJ.almost,h.weak,ae_restrict_mem measurableSet_Ioc] with t ht hw ht'
  apply moment_fatou ht.density
  intro j
  rw [hw,primitive]
  refine add_le_add ?_ (hJ.moment_bound W hm ⟨ht'.1.le,ht'.2⟩ j)
  exact (integral_mono ((truncation n j).int hf) (Expected.integrable hi)
    (fun v => mul_le_mul_of_nonneg_right (truncation_le n j v) (hf.nonneg v))).trans
      (Expected.le hi)

end Transport
end FengWangKac.Boltzmann
