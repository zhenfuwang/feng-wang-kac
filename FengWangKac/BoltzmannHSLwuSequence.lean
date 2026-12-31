import FengWangKac.BoltzmannHSLwuSample
import FengWangKac.BoltzmannHSLwuExtension

/-! # A single exchangeable probability carrying every hierarchy marginal -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

open Preorder

def firstLabels (n : ℕ) (x : ℕ → Velocity) : Configuration n := fun i => x i

theorem measurable_firstLabels (n : ℕ) : Measurable (firstLabels n) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

namespace Extension

def toHead (n : ℕ) (V : Configuration (n+1)) : Head n :=
  fun i => V ⟨i,Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩

def fromHead (n : ℕ) (V : Head n) : Configuration (n+1) :=
  fun i => V ⟨i,Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩

theorem toHead_meas (n : ℕ) : Measurable (toHead n) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

theorem fromHead_meas (n : ℕ) : Measurable (fromHead n) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

def ordered (U : ∀ k, Configuration k → ℝ) (n : ℕ) :=
  (blockLaw (U (n+1))).map (toHead n)

theorem ordered_prob (h : Consistent A₁ I) (n : ℕ) : IsProbabilityMeasure (ordered A₁ n) := by
  haveI := (h.law (n+1)).prob
  exact Measure.isProbabilityMeasure_map (toHead_meas n).aemeasurable

theorem ordered_joint (h : Consistent A₁ I) (n : ℕ) :
    (joint (ordered A₁) n).fst = ordered A₁ n := by
  let e := Fin.castLEEmb (Nat.le_succ (n+1))
  have hp := h.select e
  unfold joint ordered
  rw [Measure.fst,Measure.map_map (glue n).symm.measurable (toHead_meas _),
    Measure.map_map measurable_fst ((glue n).symm.measurable.comp (toHead_meas _)),
    ← hp.map_eq,Measure.map_map (toHead_meas _) hp.measurable]
  rfl

theorem prefix_law (h : Consistent A₁ I) :
    ∃ μ : Measure (ℕ → Velocity), IsProbabilityMeasure μ ∧
      ∀ n, MeasurePreserving (firstLabels n) μ (blockLaw (A₁ n)) := by
  haveI : ∀ n, IsProbabilityMeasure (ordered A₁ n) := ordered_prob h
  obtain ⟨μ,hμ,hp⟩ := extend (ordered A₁) (ordered_joint h)
  have hs (n : ℕ) : MeasurePreserving (firstLabels (n+1)) μ (blockLaw (A₁ (n+1))) := by
    refine ⟨measurable_firstLabels _,?_⟩
    have he : firstLabels (n+1) = fromHead n ∘ frestrictLe n := rfl
    rw [he,← Measure.map_map (fromHead_meas _) (measurable_frestrictLe _),hp,ordered,
      Measure.map_map (fromHead_meas _) (toHead_meas _)]
    exact Measure.map_id
  exact ⟨μ,hμ,fun n => (h.select (Fin.castLEEmb (Nat.le_succ n))).comp (hs n)⟩

end Extension

def observeLabels (ι : Fin n ↪ ℕ) (x : ℕ → Velocity) : Configuration n := x ∘ ι

/-- A probability on velocity sequences with the prescribed law on every
ordered finite set of distinct indices. -/
structure Sequence (U : ∀ k, Configuration k → ℝ) where
  μ : Measure (ℕ → Velocity)
  prob : IsProbabilityMeasure μ
  read : ∀ {k} (ι : Fin k ↪ ℕ), MeasurePreserving (observeLabels ι) μ (blockLaw (U k))

attribute [instance] Sequence.prob

theorem Consistent.sequence (h : Consistent A₁ I) : Nonempty (Sequence A₁) := by
  obtain ⟨μ,hμ,hp⟩ := Extension.prefix_law h
  refine ⟨μ,hμ,fun {k} ι => ?_⟩
  let n := Finset.univ.sup ι + 1
  let e : Fin k ↪ Fin n := ⟨fun i => ⟨ι i,Nat.lt_succ_of_le (Finset.le_sup (f := ι)
    (Finset.mem_univ _))⟩,fun _ _ he => ι.injective (congrArg Fin.val he)⟩
  exact (h.select e).comp (hp n)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
