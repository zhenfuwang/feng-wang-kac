import FengWangKac.BoltzmannEntropySupportScale

/-! # A collision bound using the conserved energy and the local Fisher integral -/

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

theorem weighted_left (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H₁)
    (hH : 0 ≤ H₁) (hr : 0 < r) (hM : Expected volume (fun v => linearEnergy v*h v) M) :
    Expected (volume.prod volume) (fun p : Pair =>
      speed p^γ * (speed p^2 * product h h p) * linearEnergy p.1)
      (weight γ r * (1+r^2*H₁)*M) := by
  have hm : Measurable (product h h) :=
    (hh.measurable.comp measurable_fst).mul (hh.measurable.comp measurable_snd)
  refine Temporal.joint (((continuous_speed.measurable.pow_const γ).mul
    ((continuous_speed.measurable.pow_const 2).mul hm)).mul (by unfold linearEnergy; fun_prop))
    (fun p => mul_nonneg (mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (mul_nonneg
      (sq_nonneg _) (mul_nonneg (hh.nonneg _) (hh.nonneg _))))
      (zero_le_one.trans (linearEnergy_one _)))
    (hM.scale (mul_nonneg (weight_nn hr γ) (by positivity : 0 ≤ 1+r^2*H₁)))
    (ae_of_all _ fun v => ?_)
  rw [mul_comm (weight γ r * (1+r^2*H₁))]
  convert (second_price hh hγ hi hr v).scale
    (mul_nonneg (zero_le_one.trans (linearEnergy_one v)) (hh.nonneg v)) using 1
  funext w
  simp only [product]
  ring

theorem weighted_radial (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H₁)
    (hH : 0 ≤ H₁) (hr : 0 < r) (hM : Expected volume (fun v => linearEnergy v*h v) M) :
    Expected (radialPairs γ) (fun p => pairSize p * (speed p^2 * product h h p))
      (weight γ r * (1+r^2*H₁) * (2*M)) := by
  rw [radial_expected,Measure.volume_eq_prod]
  have hx := weighted_left hh hγ hi hH hr hM
  have hm : Measurable (product h h) :=
    (hh.measurable.comp measurable_fst).mul (hh.measurable.comp measurable_snd)
  refine ((hx.add (Temporal.reverse hx)).trans (by ring_nf; exact le_rfl)).mono
    (by unfold pairSize energy speed relative; fun_prop)
    (fun p => mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _)
      (mul_nonneg (pairSize_pos _).le (mul_nonneg
        (sq_nonneg _) (mul_nonneg (hh.nonneg _) (hh.nonneg _))))) (fun p => ?_)
  have hp : 0 ≤ product h h p := mul_nonneg (hh.nonneg _) (hh.nonneg _)
  have hs := speed_nonneg p
  have he : pairSize p ≤ linearEnergy p.1 + linearEnergy p.2 := by
    unfold pairSize energy linearEnergy
    linarith
  rw [speed_swap,show product h h p.swap = product h h p by exact mul_comm _ _]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    he (by positivity : 0 ≤ speed p^2 * product h h p))
    (Real.rpow_nonneg hs γ)).trans_eq (by simp only [Prod.fst_swap]; ring)

end EntropySupport
end FengWangKac.Boltzmann
