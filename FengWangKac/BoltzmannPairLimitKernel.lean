import FengWangKac.BoltzmannPairLimitDual

/-! # A bounded pair observable representing a dual collision test -/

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

structure Test {E : Type*} [MeasurableSpace E] (H : E → ℝ) (M : ℝ) : Prop where
  measurable : Measurable H
  nonneg : 0 ≤ M
  bound : ∀ z, |H z| ≤ M

variable {E : Type*} [MeasurableSpace E] {ρ : Measure E}
variable {A : Jump ρ} {y z : E → ℝ} {h : E × Direction → ℝ}

theorem Test.int (hz : Test z M) (hy : Integrable y ρ) :
    Integrable (fun x => y x * z x) ρ :=
  right_int hy hz.measurable hz.bound

theorem Test.reward (ht : Test h M) (A : Jump ρ) :
    Test (PairLimit.reward A h) (M + (exp M + 1)) := by
  refine ⟨ht.measurable.sub ((ht.measurable.comp A.flip.measurable).exp.sub measurable_const),
    add_nonneg ht.nonneg (by positivity),fun x => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (ht.bound _) (exp_bound (ht.bound _)))

theorem Test.payoff [SFinite ρ] (ht : Test h M) (hk : A.Bounded K) (hy : Integrable y ρ) :
    (∫ x, PairLimit.payoff A h y x ∂A.law) =
    ∫ a, y a * (∫ σ, A.rate (a,σ) * PairLimit.reward A h (a,σ) ∂surface) ∂ρ := by
  rw [reward_eq hk hy ht.measurable ht.bound,
    Jump.disintegrate ((ht.reward A).int (hk.source hy))]
  simp_rw [mul_left_comm (A.rate _) (y _),integral_const_mul]

def observable (W : Rate) (H : Event → ℝ) (p : Pair) :=
  ∫ σ, W (p,σ) * reward W.pair H (p,σ) ∂surface

theorem Test.observable (ht : Test H M) (hk : W.pair.Bounded K) :
    Test (PairLimit.observable W H) (K * (M + (exp M + 1))) := by
  have hr := ht.reward W.pair
  refine ⟨(W.measurable.mul hr.measurable).stronglyMeasurable.integral_prod_right'.measurable,
    mul_nonneg hk.nonneg hr.nonneg,fun p => ?_⟩
  have hi := right_int (hk.integrable p)
    (hr.measurable.comp (measurable_const.prodMk measurable_id)) (fun σ => hr.bound (p,σ))
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono hi.abs ((hk.integrable p).mul_const (M + (exp M + 1))) ?_).trans ?_
  · intro σ
    dsimp only [Function.comp_apply,id_eq]
    rw [abs_mul,abs_of_nonneg (W.pair.nonneg _)]
    exact mul_le_mul_of_nonneg_left (hr.bound _) (W.nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hk.bound p) hr.nonneg

end Continuation.PairLimit
end FengWangKac.Boltzmann
