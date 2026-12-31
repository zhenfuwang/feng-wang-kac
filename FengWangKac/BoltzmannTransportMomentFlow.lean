import FengWangKac.BoltzmannTransportPolynomial

/-! # One-step moment estimates using integrable Fisher information -/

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

open TimeScore

theorem moment_cost (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H₁)
    (hH : 0 ≤ H₁) (hb : FirstMoment b) (hM : EvenMoment h n M) :
    Expected (full b γ).law (fun z => energy (before z)^n * quadraticCost h z)
      (((1+H₁)*(2^(n+1)*M))*ClassicalUpgrade.moment b) := by
  have hm : Measurable (fun z => energy (before z)^n * quadraticCost h z) := by
    have hp : Measurable (quadraticCost h) :=
      (continuous_speed.measurable.comp before_meas).mul (displacement_meas hh.measurable)
    exact (((show Measurable energy by unfold energy; fun_prop).comp before_meas).pow_const _).mul hp
  have hn (e : Event) : 0 ≤ energy (before e)^n * quadraticCost h e :=
    mul_nonneg (pow_nonneg (energy_nonneg _) _) (mul_nonneg (speed_nonneg _) (displacement_nn hh _))
  refine sample_expected hb γ hm hn (fun s hs => ?_)
  have hx := (orbit_cost (moment_radial hh hγ hi hH hM) 0).scale hs.1.le
  have hμ : Measurable (fun z : Spin × Velocity => eventAt z.2 s z.1) :=
    sample_measurable.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  refine (hx.trans (mul_comm _ _).le).mono_ae (hm.comp hμ)
    (ae_of_all _ fun _ => hn _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  have hp : 0 ≤ product h h (before (eventAt z.2 s z.1)) :=
    mul_nonneg (hh.nonneg _) (hh.nonneg _)
  unfold quadraticCost Comparison.displacement
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sample_shift z hz hs) hp) (speed_nonneg _))
      (pow_nonneg (energy_nonneg _) _)).trans_eq (by rw [sample_before]; ring)

theorem pair_motion_moment (hh : Density h) (n j : ℕ) (z : Event) :
    ‖pairMotion h (truncation n j).ψ z‖ ≤
    coefficient n/2 * (energy (before z)^n * quadraticCost h z) := by
  have hp : 0 ≤ product h h (before z) := mul_nonneg (hh.nonneg _) (hh.nonneg _)
  rw [pairMotion,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hp,
    abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (truncation_change n j z) hp) zero_le_two).trans_eq ?_
  unfold quadraticCost Comparison.displacement
  ring

def momentPrice (b : Angular) (n : ℕ) (M : ℝ) :=
  coefficient n/2 * (2^(n+1)*M) * ClassicalUpgrade.moment b

theorem Slice.moment_flow (h : Slice f J) (W : Dynamics b γ) (hM : EvenMoment f n M) (j : ℕ) :
    ‖flow (full b γ) f (truncation n j).ψ‖ ≤ (1+J)*momentPrice b n M := by
  rw [h.flow_eq_pair W]
  have hi := (moment_cost h.density W.soft
    (inverse_rough h.density h.fisher) (sq_nonneg _) W.moment hM).scale
      (div_nonneg (coefficient_nn n) zero_le_two)
  rw [sq_sqrt h.nonneg] at hi
  exact (norm_integral_le_of_norm_le hi.integrable
    (ae_of_all _ (pair_motion_moment h.density n j))).trans
      (hi.le.trans_eq (by unfold momentPrice; ring))

end Transport
end FengWangKac.Boltzmann
