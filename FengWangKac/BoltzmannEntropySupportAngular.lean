import FengWangKac.BoltzmannEntropySupportRadial

/-! # From the weighted radial estimate to the logarithmic drift -/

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

open TimeScore

theorem angular_price (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H₁)
    (hH : 0 ≤ H₁) (hr : 0 < r) (hb : FirstMoment b)
    (hM : Expected volume (fun v => linearEnergy v*h v) M) :
    Expected (full b γ).law (fun z => pairSize (before z) * Transport.quadraticCost h z)
      ((weight γ r * (1+r^2*H₁) * (2*M))*ClassicalUpgrade.moment b) := by
  have hm : Measurable (fun z => pairSize (before z) * Transport.quadraticCost h z) := by
    have hp : Measurable (Transport.quadraticCost h) :=
      (continuous_speed.measurable.comp before_meas).mul (displacement_meas hh.measurable)
    exact ((show Measurable pairSize by unfold pairSize energy; fun_prop).comp before_meas).mul hp
  have hn (e : Event) : 0 ≤ pairSize (before e) * Transport.quadraticCost h e :=
    mul_nonneg (pairSize_pos _).le (mul_nonneg (speed_nonneg _) (displacement_nn hh _))
  refine sample_expected hb γ hm hn (fun s hs => ?_)
  have hx := (orbit_cost (weighted_radial hh hγ hi hH hr hM) 0).scale hs.1.le
  have hμ : Measurable (fun z : Spin × Velocity => eventAt z.2 s z.1) :=
    sample_measurable.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  refine (hx.trans (mul_comm _ _).le).mono_ae (hm.comp hμ)
    (ae_of_all _ fun _ => hn _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  have hp : 0 ≤ product h h (before (eventAt z.2 s z.1)) :=
    mul_nonneg (hh.nonneg _) (hh.nonneg _)
  unfold Transport.quadraticCost Comparison.displacement
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sample_shift z hz hs) hp) (speed_nonneg _))
      (pairSize_pos _).le).trans_eq (by rw [sample_before]; ring)

def driftPrice (b : Angular) (L M : ℝ) := (3*L+2*L^2)*M*ClassicalUpgrade.moment b

theorem logarithmic_drift (hf : Appendix.Datum f C a L) (hh : Slice h J)
    (W : Dynamics b γ) (hr : 0 < r) (hM : Expected volume (fun v => linearEnergy v*h v) M)
    (n : ℕ) : ‖flow (full b γ) h (depthTest hf n).ψ‖ ≤
      weight γ r * driftPrice b L M * (1+r^2*J) := by
  rw [hh.flow_eq_pair W]
  have hL := hf.nonneg
  have hi := (angular_price hh.density W.soft (inverse_rough hh.density hh.fisher)
    (sq_nonneg _) hr W.moment hM).scale (show 0 ≤ (3*L+2*L^2)/2 by positivity)
  rw [sq_sqrt hh.nonneg] at hi
  refine (norm_integral_le_of_norm_le hi.integrable ?_).trans
    (hi.le.trans_eq (by unfold driftPrice; ring))
  filter_upwards with z
  have hp : 0 ≤ product h h (before z) := mul_nonneg (hh.density.nonneg _) (hh.density.nonneg _)
  rw [pairMotion,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hp,
    abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (saturated_pair hf (fraction_range n) z) hp) zero_le_two).trans_eq ?_
  unfold Transport.quadraticCost Comparison.displacement
  ring

end EntropySupport
end FengWangKac.Boltzmann
