import FengWangKac.BoltzmannEntropySupportLimit

/-! # A moment recurrence forces pointwise support in a half-line -/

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

variable {X : Ω → ℝ} [IsProbabilityMeasure μ]

theorem scalar_powers (hx : ∀ x, 0 ≤ X x)
    (h : ∀ n : ℕ, (∫ x, X x^(n+1) ∂μ) ≤ L*(∫ x, X x^n ∂μ)) :
    0 ≤ L ∧ ∀ n : ℕ, (∫ x, X x^n ∂μ) ≤ L^n := by
  have hL : 0 ≤ L := by
    have hh : 0 ≤ ∫ x, X x ∂μ := integral_nonneg hx
    exact hh.trans (by simpa using h 0)
  refine ⟨hL,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' L]
    exact (h n).trans (mul_le_mul_of_nonneg_left ih hL)

theorem power_halfline (hm : Measurable X) (hx : ∀ x, 0 ≤ X x)
    (hi : ∀ n : ℕ, Integrable (fun x => X x^n) μ) (hL : 0 ≤ L)
    (h : ∀ n : ℕ, (∫ x, X x^n ∂μ) ≤ L^n) (he : 0 < ε) :
    ∀ᵐ x ∂μ, X x ≤ L+ε := by
  let D := {x | L+ε < X x}
  have hd : MeasurableSet D := measurableSet_lt measurable_const hm
  have hp : 0 < L+ε := by positivity
  have hh (n : ℕ) : μ.real D ≤ (L/(L+ε))^n := by
    rw [div_pow,le_div_iff₀ (pow_pos hp n)]
    have hl : (∫ _ in D, (L+ε)^n ∂μ) ≤ ∫ x in D, X x^n ∂μ :=
      integral_mono_ae (integrable_const _) (hi n).integrableOn
        ((ae_restrict_mem hd).mono fun _ hv => pow_le_pow_left₀ hp.le (le_of_lt hv) _)
    rw [setIntegral_const,smul_eq_mul] at hl
    exact hl.trans ((integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun _ => pow_nonneg (hx _) _) (hi n)).trans (h n))
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hL hp.le)
    ((div_lt_one hp).mpr (by linarith))
  have hd' : μ D = 0 := (measureReal_eq_zero_iff).mp
    (le_antisymm (ge_of_tendsto' h₀ hh) measureReal_nonneg)
  rw [ae_iff]
  simpa only [not_le] using hd'

theorem scalar_support (hm : Measurable X) (hx : ∀ x, 0 ≤ X x)
    (hi : ∀ n : ℕ, Integrable (fun x => X x^n) μ)
    (h : ∀ n : ℕ, (∫ x, X x^(n+1) ∂μ) ≤ L*(∫ x, X x^n ∂μ)) :
    ∀ᵐ x ∂μ, X x ≤ L := by
  obtain ⟨hL,hh⟩ := scalar_powers hx h
  have ht : Tendsto (fun n => L + fraction n) atTop (𝓝 L) := by
    simpa using fraction_limit.const_add L
  filter_upwards [ae_all_iff.mpr (fun n => power_halfline hm hx hi hL hh (fraction_range n).1)]
    with x h'
  exact ge_of_tendsto' ht h'

end EntropySupport
end FengWangKac.Boltzmann
