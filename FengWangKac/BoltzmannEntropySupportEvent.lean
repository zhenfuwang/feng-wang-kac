import FengWangKac.BoltzmannEntropySupportCeiling

/-! # Uniform-in-time event estimate at the initial entropy threshold -/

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

theorem event_bound (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hn : 2 ≤ n) (ht : 0 ≤ t) (hd : 0 < δ) (D : Set (Configuration n)) :
    (∫ V in D, particles hf hb hγ n t V) ≤
      (∫ V in D, ceiling (initialCost f+δ) V) + (spread f/δ^2)/(n:ℝ) := by
  let R := exp (initialCost f+δ) * thermalScale 1
  have hR : 0 ≤ R := mul_nonneg (exp_pos _).le (thermalScale_pos zero_lt_one).le
  have ha : 0 < (1:ℝ)/(2*1) := by norm_num
  have he : ⇑(upper n R ha) =ᵐ[volume] ceiling (initialCost f+δ) := by
    rw [ceiling_profile]
    exact upper_ae _ _ _
  have hy : 0 ≤ upper n R ha := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [upper_ae n R ha] with V hv
    exact (profile_nonneg hR _ V).trans_eq hv.symm
  have hl := hf.datum.law hn hb hγ.nonpos ht
  have hi := (upper_envelope n C hf.datum.decay).integrable_of_mem (hf.datum.initial_mem n)
  have hc := event_order hn hb hγ.nonpos ht (hf.datum.initial_mem n).1 hy hi
    (upper_envelope _ _ _) hl.integrable (hl.mass.trans (hf.datum.initial_mass n).symm) D
  rw [particles,dif_pos hn]
  refine hc.trans (add_le_add (integral_congr_ae (ae_restrict_of_ae he)).le ?_)
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (excess_bound hf (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ)) hd)
  filter_upwards [hf.datum.initial_ae n,he] with V hv hw
  rw [hv,hw]

end EntropySupport
end FengWangKac.Boltzmann
