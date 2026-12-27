import FengWangKac.BoltzmannUniformSolution

/-! # Symmetrizing the bounded generator at the two endpoints of an edge -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

def firstDrift (W : Rate) (ψ : Velocity → ℝ) :=
  W.pair.generator (fun p => ψ p.1)

def both (W : Rate) (ψ : Velocity → ℝ) (p : Pair) :=
  (1/2:ℝ)*(firstDrift W ψ p + firstDrift W ψ p.swap)

theorem firstDrift_meas (W : Rate) (hm : Measurable ψ) : Measurable (firstDrift W ψ) :=
  (W.measurable.mul ((hm.comp (measurable_fst.comp W.pair.measurable_target)).sub
    (hm.comp (measurable_fst.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable

theorem both_meas (W : Rate) (hm : Measurable ψ) : Measurable (both W ψ) :=
  measurable_const.mul ((firstDrift_meas W hm).add ((firstDrift_meas W hm).comp measurable_swap))

theorem both_swap (W : Rate) (ψ : Velocity → ℝ) (p : Pair) : both W ψ p.swap = both W ψ p := by
  rw [both,both,Prod.swap_swap,add_comm]

theorem firstDrift_eq (W : Rate) (ψ : Velocity → ℝ) (p : Pair) :
    firstDrift W ψ p = ∫ σ, W (p,σ)*(ψ (outgoing p σ).1-ψ p.1) ∂surface := by
  simp only [firstDrift,Jump.generator,Jump.move,Rate.pair_target,after]
  rfl

theorem secondDrift_eq (W : Rate) (ψ : Velocity → ℝ) (p : Pair) :
    firstDrift W ψ p.swap = ∫ σ, W (p,σ)*(ψ (outgoing p σ).2-ψ p.2) ∂surface := by
  rw [firstDrift_eq,← (turn_preserving (LinearIsometryEquiv.neg ℝ)).integral_comp'
    (fun σ => W (p.swap,σ)*(ψ (outgoing p.swap σ).1-ψ p.swap.1))]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change W (p.swap,-σ)*(ψ (outgoing p.swap (-σ)).1-ψ p.swap.1) = _
  rw [outgoing_swap,show W (p.swap,-σ) = W (p,σ) from W.exchange_eq (p,σ)]
  rfl

theorem Clock.both_eq (h : Clock W L) (hm : Measurable ψ) (hb : ∀ v, ‖ψ v‖ ≤ B)
    (p : Pair) : both W ψ p = (1/2:ℝ) * ∫ σ, W (p,σ)*weakFlux ψ p σ ∂surface := by
  have hi (P : Pair → ℝ) (hp : Measurable P) (hu : ∀ q, ‖P q‖ ≤ B) :
      Integrable (fun σ => W (p,σ)*(P (outgoing p σ)-P p)) surface := by
    have hw : Integrable (fun σ => W (p,σ)) surface := h.bounded.integrable p
    simp_rw [mul_sub]
    exact (h.gain_integrable hp hu p).sub (hw.mul_const _)
  rw [both,firstDrift_eq,secondDrift_eq,
    ← integral_add (hi (fun q => ψ q.1) (hm.comp measurable_fst) (fun _ => hb _))
      (hi (fun q => ψ q.2) (hm.comp measurable_snd) (fun _ => hb _))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  unfold weakFlux Boltzmann.pairSum
  ring

end Uniformization

end FengWangKac.Boltzmann
