import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import FengWangKac.BoltzmannHSLwuDefs

/-! # Extending consistent finite velocity distributions to a sequence -/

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

namespace Extension
open ProbabilityTheory Preorder

abbrev Head (n : ℕ) := (Finset.Iic n) → Velocity
abbrev Tail (n : ℕ) := (Finset.Ioc n (n+1)) → Velocity

def glue (n : ℕ) : Head n × Tail n ≃ᵐ Head (n+1) :=
  MeasurableEquiv.IicProdIoc (X := fun _ : ℕ => Velocity) (Nat.le_succ n)

def unitTail (n : ℕ) : Velocity ≃ᵐ Tail n :=
  MeasurableEquiv.piSingleton (X := fun _ => Velocity) n

variable (A : ∀ n, Measure (Head n)) [∀ n, IsProbabilityMeasure (A n)]

def joint (n : ℕ) : Measure (Head n × Tail n) := (A (n+1)).map (glue n).symm

instance (n : ℕ) : IsProbabilityMeasure (joint A n) :=
  Measure.isProbabilityMeasure_map (glue n).symm.measurable.aemeasurable

def next (n : ℕ) : Kernel (Head n) Velocity := (joint A n).condKernel.map (unitTail n).symm

instance (n : ℕ) : IsMarkovKernel (next A n) :=
  Kernel.IsMarkovKernel.map _ (unitTail n).symm.measurable

theorem combine (n : ℕ) :
    (next A n).map (unitTail n) = (joint A n).condKernel := by
  ext x
  rw [next,Kernel.map_apply _ (unitTail n).measurable,
    Kernel.map_apply _ (unitTail n).symm.measurable,
    Measure.map_map (unitTail n).measurable (unitTail n).symm.measurable]
  simp

theorem one (n : ℕ) (hs : (joint A n).fst = A n) :
    (Kernel.partialTraj (X := fun _ => Velocity) (next A) n (n+1)) ∘ₘ A n = A (n+1) := by
  rw [Kernel.partialTraj_succ_self]
  change ((Kernel.id ×ₖ (next A n).map (unitTail n)).map (glue n)) ∘ₘ A n = _
  rw [combine,← Measure.map_comp _ _ (glue n).measurable,← Measure.compProd_eq_comp_prod,
    ← hs,Measure.disintegrate _ _]
  unfold joint
  rw [Measure.map_map (glue n).measurable (glue n).symm.measurable]
  simp

theorem extend (hs : ∀ n, (joint A n).fst = A n) :
    ∃ μ : Measure (ℕ → Velocity), IsProbabilityMeasure μ ∧
      ∀ n, μ.map (frestrictLe n) = A n := by
  let K := Kernel.traj (X := fun _ => Velocity) (next A) 0
  refine ⟨K ∘ₘ A 0,by infer_instance,fun n => ?_⟩
  unfold K
  rw [Measure.map_comp _ _ (measurable_frestrictLe n),Kernel.traj_map_frestrictLe]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Kernel.partialTraj_succ_eq_comp (Nat.zero_le _),← Measure.comp_assoc,ih,one _ n (hs n)]

end Extension

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
