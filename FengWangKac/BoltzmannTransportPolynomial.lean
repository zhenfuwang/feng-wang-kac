import FengWangKac.BoltzmannTransportPowerCost

/-! # Polynomial moment bounds for the radial collision measure -/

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

def EvenMoment (f : Velocity → ℝ) (n : ℕ) (M : ℝ) :=
  Expected volume (fun v => (‖v‖^2)^n * f v) M

theorem moment_radial_left (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H₁)
    (hH : 0 ≤ H₁) (hM : EvenMoment h n M) :
    Expected (volume.prod volume) (fun p : Pair =>
      speed p^γ * (speed p^2 * product h h p) * (‖p.1‖^2)^n) ((1+H₁)*M) := by
  have hm : Measurable (product h h) :=
    (hh.measurable.comp measurable_fst).mul (hh.measurable.comp measurable_snd)
  refine Temporal.joint (((continuous_speed.measurable.pow_const γ).mul
    ((continuous_speed.measurable.pow_const 2).mul hm)).mul (by fun_prop))
    (fun p => mul_nonneg (mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (mul_nonneg
      (sq_nonneg _) (mul_nonneg (hh.nonneg _) (hh.nonneg _)))) (by positivity))
    (Expected.scale hM (by positivity : 0 ≤ 1+H₁)) (ae_of_all _ fun v => ?_)
  rw [mul_comm (1+H₁)]
  convert (second_kinetic hh hγ hi v).scale
    (mul_nonneg (pow_nonneg (sq_nonneg ‖v‖) n) (hh.nonneg v)) using 1
  funext w
  simp only [product]
  ring

theorem energy_power (p : Pair) (n : ℕ) :
    energy p^n ≤ 2^n*((‖p.1‖^2)^n + (‖p.2‖^2)^n) := by
  have he : energy p ≤ 2 * max (‖p.1‖^2) (‖p.2‖^2) :=
    (add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm
  refine (pow_le_pow_left₀ (energy_nonneg _) he n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (‖p.1‖^2) (‖p.2‖^2) with ht|ht
  · rw [max_eq_right ht]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left ht]
  exact le_add_of_nonneg_right (by positivity)

theorem moment_radial (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H₁)
    (hH : 0 ≤ H₁) (hM : EvenMoment h n M) :
    Expected (radialPairs γ) (fun p => energy p^n * (speed p^2 * product h h p))
      ((1+H₁)*(2^(n+1)*M)) := by
  rw [radial_expected,Measure.volume_eq_prod]
  have hx := moment_radial_left hh hγ hi hH hM
  have hm : Measurable (product h h) :=
    (hh.measurable.comp measurable_fst).mul (hh.measurable.comp measurable_snd)
  refine (((hx.add (Temporal.reverse hx)).scale (by positivity : (0:ℝ) ≤ 2^n)).trans
    (by ring_nf; exact le_rfl)).mono (by unfold energy speed relative; fun_prop)
    (fun p => mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _)
      (mul_nonneg (pow_nonneg (energy_nonneg _) _) (mul_nonneg
        (sq_nonneg _) (mul_nonneg (hh.nonneg _) (hh.nonneg _))))) (fun p => ?_)
  have hp : 0 ≤ product h h p := mul_nonneg (hh.nonneg _) (hh.nonneg _)
  have hs := speed_nonneg p
  rw [speed_swap,show product h h p.swap = product h h p by exact mul_comm _ _]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (energy_power p n) (by positivity : 0 ≤ speed p^2 * product h h p))
    (Real.rpow_nonneg hs γ)).trans_eq (by simp only [Prod.fst_swap]; ring)

end Transport
end FengWangKac.Boltzmann
