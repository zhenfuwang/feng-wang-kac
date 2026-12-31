import FengWangKac.BoltzmannHSLxtCount
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # A countable determining family with common Lipschitz bounds on each level -/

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

open TopologicalSpace

def level (n : ℕ) := {p : C(Velocity, ℝ) | SmoothProbe p n n}

instance (n : ℕ) : Nonempty (level n) := by
  refine ⟨⟨0,⟨measurable_const,Nat.cast_nonneg _,fun v w => ?_⟩,
    contDiff_const,fun v => ⟨le_rfl,Nat.cast_nonneg _⟩⟩⟩
  simp
  positivity

def reading (n j : ℕ) : Observable :=
  ⟨(denseSeq (level n) j).val,n,n,(denseSeq (level n) j).property⟩

def ensemble (p : Observable) : ℕ → Observable
  | 0 => p
  | j+1 => reading j.unpair.1 j.unpair.2

/-- Pointwise density together with a uniform bound on each approximating
sequence controls both scalar readings and their collision drifts. -/
def CompleteList (P : ℕ → Observable) : Prop :=
  ∀ p : Observable, ∃ R : ℝ, ∃ σ : ℕ → ℕ, (∀ n, (P (σ n)).K = R ∧ (P (σ n)).M = R) ∧
    ∀ v, Tendsto (fun n => (P (σ n)).ψ v) atTop (𝓝 (p.ψ v))

theorem ensemble_complete (p : Observable) : CompleteList (ensemble p) := by
  intro q
  obtain ⟨n,hn⟩ := exists_nat_gt (max q.K q.M)
  have hh : SmoothProbe q.ψ n n := by
    refine ⟨⟨q.regular.meas,Nat.cast_nonneg _,fun v w => ?_⟩,q.regular.regular,fun v => ?_⟩
    · exact (q.regular.bound v w).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans hn.le) (norm_nonneg _))
    exact ⟨(q.regular.range v).1,(q.regular.range v).2.trans
      ((le_max_right _ _).trans hn.le)⟩
  let z : level n := ⟨⟨q.ψ,q.regular.regular.continuous⟩,hh⟩
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq (level n) z)
  choose σ hσ using hu
  refine ⟨n,fun i => Nat.pair n (σ i)+1,fun i => ?_,fun v => ?_⟩
  · simp only [ensemble,Nat.unpair_pair,reading,and_self]
  have hc : Continuous (fun z : level n => z.val v) := by fun_prop
  have hs (i : ℕ) : ensemble p (Nat.pair n (σ i) + 1) = reading n (σ i) := by
    rw [ensemble,Nat.unpair_pair]
  simp_rw [hs]
  exact ((hc.tendsto z).comp ht).congr (fun i => by
    simp only [Function.comp_apply,reading,hσ])

end Transport
end FengWangKac.Boltzmann
