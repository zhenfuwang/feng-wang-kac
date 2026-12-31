import FengWangKac.BoltzmannPairLimitKernel

/-! # The lower bound for each particle pair under a dominated collision law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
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

theorem Test.lift (ht : Test H M) (i j : Fin n) : Test (H ∘ event i j) M :=
  ⟨ht.measurable.comp (continuous_event i j).measurable,ht.nonneg,fun _ => ht.bound _⟩

theorem lift_payoff (ht : Test H M) (hw : W.pair.Bounded K) (h : i ≠ j)
    (hi : Integrable F) :
    (∫ x, payoff (W.particle h) (H ∘ event i j) F x ∂(W.particle h).law) =
      ∫ V, F V * observable W H (extract i j V) := by
  rw [(ht.lift i j).payoff (Rate.bounded_particle h hw) hi]
  simp only [reward,Rate.particle,Function.comp_apply,event_reversal]
  rfl

theorem pair_le (ht : Test H M) (hw : W.pair.Bounded K)
    (hle : ∀ x, W x ≤ W' x) (h : i ≠ j) (hi : Integrable F)
    (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (he : Equilibrium g) (hg : PositiveDensity g)
    (hf : (W'.particle h).FiniteTerms F (tensorDensity g)) :
    (∫ V, F V * observable W H (extract i j V)) ≤ costPair W' F (tensorDensity g) i j := by
  have hv (x : Attempt n) : tensorDensity g ((W'.particle h).target x) = tensorDensity g x.1 := by
    rw [Rate.particle_target]
    exact (div_eq_one_iff_eq (tensorDensity_pos hg.pos x.1).ne').mp
      ((tensor_ratio hg h x).trans (he.ratio hg _))
  have hm : (W.particle h).law ≤ (W'.particle h).law :=
    withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hle (event i j x)))
  rw [← lift_payoff ht hw h hi,costPair_eq W' _ _ h]
  refine le_trans ?_ (integral_mono_measure hm
    ((hf.pointwise hp (tensorDensity_pos hg.pos)).mono fun _ hz => hz.1) hf.cost)
  have hh := ht.lift i j
  refine integral_mono_ae (payoff_int (Rate.bounded_particle h hw) hi hh.measurable hh.bound)
    (hf.cost.mono_measure hm) ?_
  exact (Measure.absolutelyContinuous_of_le hm).ae_le
    (payoff_le hf hp (tensorDensity_pos hg.pos) hv (H ∘ event i j))

end Continuation.PairLimit
end FengWangKac.Boltzmann
