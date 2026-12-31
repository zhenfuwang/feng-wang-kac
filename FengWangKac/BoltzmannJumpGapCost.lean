import FengWangKac.BoltzmannJumpGapSize
import FengWangKac.BoltzmannEventLoss

/-! # One equilibrium collision cost is twice the normalized dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

variable {k : Fin n}

theorem twice_cost (hn : 2 ≤ n) (hx : ExchangeableDensity F)
    (he : Equilibrium g) (hg : PositiveDensity g) (hi : FiniteProduction W F g k) (h : i ≠ j) :
    2 * dissipation W F g = costPair W F (tensorDensity g) i j := by
  have hh {i j : Fin n} (hij : i ≠ j) :
      logPair W F (tensorDensity g) i j + costPair W F (tensorDensity g) i j = 0 := by
    rw [pair_entropy hg hij (hi.pair i j hij)]
    simp [excess,he.ratio hg]
  refine twice_normalization hn ?_
  intro u v huv
  linarith only [hh huv.ne,hh h,logPair_common W hx hg huv.ne h]

theorem raw_cost (he : Equilibrium g) (hg : PositiveDensity g) (W : Rate) (h : i ≠ j)
    (F : Configuration n → ℝ) :
    (W.particle h).costFlux F (tensorDensity g) = eventLoss F i j := by
  funext z
  have hp := tensorDensity_pos hg.pos z.1
  rw [Jump.costFlux,likelihood,likelihood,he.particle_fixed hg,← ell_scale _ _ hp,
    mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',Rate.particle_target]
  rfl

theorem cost_subrate (he : Equilibrium g) (hg : PositiveDensity g)
    (hle : ∀ x, W x ≤ W' x) (h : i ≠ j)
    (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hf : (W'.particle h).FiniteTerms F (tensorDensity g)) :
    Integrable (eventLoss F i j) (W.particle h).law ∧
    (∫ x, eventLoss F i j x ∂(W.particle h).law) ≤ costPair W' F (tensorDensity g) i j ∧
    ∀ᵐ x ∂(W.particle h).law, 0 < F x.1 → 0 < F (nextState i j x) := by
  have hm : (W.particle h).law ≤ (W'.particle h).law :=
    withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hle (event i j x)))
  have ha := (hf.pointwise hp (tensorDensity_pos hg.pos)).mono fun _ hz => hz.1
  have hi := hf.cost
  rw [raw_cost he hg] at hi ha
  rw [costPair_eq W' _ _ h,raw_cost he hg]
  refine ⟨hi.mono_measure hm,integral_mono_measure hm ha hi,?_⟩
  have hs := hf.support
  simp only [Rate.particle_target] at hs
  exact ae_mono hm hs

end Late
end FengWangKac.Boltzmann
