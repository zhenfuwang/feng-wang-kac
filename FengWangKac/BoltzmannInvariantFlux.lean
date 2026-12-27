import FengWangKac.BoltzmannImpactFlux

/-! # Cancellation for collision invariants without a uniform frequency bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

def CollisionInvariant (φ : Velocity → ℝ) : Prop :=
  ∀ p σ, φ (outgoing p σ).1 + φ (outgoing p σ).2 = φ p.1 + φ p.2

def eventFlux (W : Rate) (f : Velocity → ℝ) (z : Event) :=
  W z * (product f f (after z) - product f f (before z))

variable {W : Rate} {φ : Velocity → ℝ}

theorem eventFlux_exchange (W : Rate) (f : Velocity → ℝ) (z : Event) :
    eventFlux W f (exchange z) = eventFlux W f z := by
  rw [eventFlux,eventFlux,W.exchange_eq,before_exchange,after_exchange]
  simp only [product,Prod.fst_swap,Prod.snd_swap]
  ring

theorem eventFlux_reversal (W : Rate) (f : Velocity → ℝ) (z : Event) :
    eventFlux W f (reversal z) = -eventFlux W f z := by
  rw [eventFlux,eventFlux,W.reverse_eq,before_reverse,after_reverse]
  ring

theorem CollisionInvariant.flux (hφ : CollisionInvariant φ)
    (hi : Integrable (fun z => φ (before z).1 * eventFlux W f z) events) :
    (∫ z, φ (before z).1 * eventFlux W f z ∂events) = 0 := by
  let F (z : Event) := φ (before z).1 * eventFlux W f z
  let G (z : Event) := F z + F (exchange z)
  have he (z) : G z = (φ (before z).1 + φ (before z).2)*eventFlux W f z := by
    simp only [G,F,before_exchange,Prod.fst_swap,eventFlux_exchange,add_mul]
  have hr (z) : G (reversal z) = -G z := by
    rw [he,he,before_reverse,eventFlux_reversal,mul_neg]
    exact congrArg (fun t => -(t * eventFlux W f z)) (hφ z.1 z.2)
  have hz := reversal_preserving.integral_comp' G
  simp only [hr,integral_neg] at hz
  have hi' : Integrable (fun z => F (exchange z)) events :=
    exchange_preserving.integrable_comp_of_integrable hi
  have hg : (∫ z, G z ∂events) = 2 * ∫ z, F z ∂events := by
    unfold G
    rw [integral_add (show Integrable F events from hi) hi',
      exchange_preserving.integral_comp' F,two_mul]
  change (∫ z, F z ∂events) = 0
  linarith only [hg,hz]

end FengWangKac.Boltzmann
