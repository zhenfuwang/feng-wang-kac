import FengWangKac.BoltzmannTransportChaos
import FengWangKac.BoltzmannCapMassBalance

/-! # A second Comparison.displacement bound from integrated one-particle Fisher information -/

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


theorem speed_second (hγ : VerySoft γ) (v : Velocity) :
    ‖v‖ ^ γ * ‖v‖ ^ 2 ≤ 1 + inverse v := by
  rcases le_total ‖v‖ 1 with hv|hv
  · exact (mul_le_mul_of_nonneg_left (show ‖v‖^2 ≤ ‖v‖ by nlinarith [norm_nonneg v])
      (Real.rpow_nonneg (norm_nonneg v) γ)).trans (speed_shift hγ v)
  have hd := zero_lt_one.trans_le hv
  rw [← Real.rpow_two,← Real.rpow_add hd]
  exact (Real.rpow_le_one_of_one_le_of_nonpos hv (by linarith [hγ.2] : γ+2 ≤ 0)).trans
    (le_add_of_nonneg_right (inverse_nn _))

theorem second_kinetic (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H₁)
    (v : Velocity) : Expected volume (fun w => speed (v,w)^γ * speed (v,w)^2*h w) (1+H₁) := by
  have h₀ : Expected volume h 1 := ⟨hh.integrable,hh.mass.le⟩
  have hm := hh.measurable
  refine (h₀.add (hi v)).mono (by unfold speed relative; fun_prop)
    (fun w => mul_nonneg (mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (sq_nonneg _))
      (hh.nonneg w)) (fun w => ?_)
  rw [show speed (v,w) = speed (w,v) from speed_swap (w,v)]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right (speed_second hγ (w-v)) (hh.nonneg w)

open TimeScore

theorem second_radial (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H₁) (hH : 0 ≤ H₁) :
    Expected (radialPairs γ) (fun p => speed p^2 * product h h p) (1+H₁) := by
  rw [radial_expected,Measure.volume_eq_prod]
  have hm : Measurable (product h h) :=
    (hh.measurable.comp measurable_fst).mul (hh.measurable.comp measurable_snd)
  have h₀ : Expected volume h 1 := ⟨hh.integrable,hh.mass.le⟩
  refine Temporal.joint ((continuous_speed.measurable.pow_const γ).mul
    ((continuous_speed.measurable.pow_const 2).mul hm))
    (fun p => mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (mul_nonneg
      (sq_nonneg _) (mul_nonneg (hh.nonneg _) (hh.nonneg _))))
    ((h₀.scale (by positivity : 0 ≤ 1+H₁)).trans (mul_one _).le) (ae_of_all _ fun v => ?_)
  rw [mul_comm]
  convert (second_kinetic hh hγ hi v).scale (hh.nonneg v) using 1
  funext w
  simp only [product]
  ring


def quadraticCost (f : Velocity → ℝ) (z : Event) :=
  speed (before z) * Comparison.displacement f z

theorem quadraticCost_bound (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H₁)
    (hH : 0 ≤ H₁) (hb : FirstMoment b) :
    Expected (full b γ).law (quadraticCost h) ((1+H₁)*ClassicalUpgrade.moment b) := by
  have hm : Measurable (quadraticCost h) :=
    (continuous_speed.measurable.comp before_meas).mul (displacement_meas hh.measurable)
  have hn (e : Event) : 0 ≤ quadraticCost h e :=
    mul_nonneg (speed_nonneg _) (displacement_nn hh _)
  refine sample_expected hb γ hm hn (fun s hs => ?_)
  have hx := (orbit_cost (second_radial hh hγ hi hH) 0).scale hs.1.le
  have hμ : Measurable (fun z : Spin × Velocity => eventAt z.2 s z.1) :=
    sample_measurable.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  refine (hx.trans (mul_comm _ _).le).mono_ae (hm.comp hμ)
    (ae_of_all _ fun _ => hn _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  have hp : 0 ≤ product h h (before (eventAt z.2 s z.1)) :=
    mul_nonneg (hh.nonneg _) (hh.nonneg _)
  unfold quadraticCost Comparison.displacement
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sample_shift z hz hs) hp) (speed_nonneg _)).trans_eq
      (by rw [sample_before]; ring)

end Transport
end FengWangKac.Boltzmann
