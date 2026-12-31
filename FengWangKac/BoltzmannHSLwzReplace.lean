import FengWangKac.BoltzmannHSLwzTensor

/-! # Finite prediction controls the law of any fixed future block -/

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

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

variable {F₁ G₁ : Configuration (k+1) → ℝ}

variable {B₁ : Configuration k → Velocity → ℝ}
variable {T₁ : Configuration k × Velocity → ℝ}

variable {m : ℕ} {S : Sequence A₁}
variable {B₂ : ℕ → Configuration k → Velocity → ℝ}

variable {B : ∀ n, Conditional A₁ I n}
variable {f₂ : (ℕ → Velocity) → Velocity → ℝ}
variable {Y₁ : (ℕ → Velocity) × Velocity → ℝ}

variable {a₁ a₂ : ℝ}

variable {T₂ : Configuration n × Configuration k → ℝ}
variable {T₃ : Configuration n × Configuration (k+1) → ℝ}
variable {Y₂ : (ℕ → Velocity) × Configuration k → ℝ}
variable {H₁ : Configuration n → ℝ}

def removeGiven (B : ∀ n, Conditional A₁ I n) (T : Configuration n × Configuration (k+1) → ℝ)
    (p : Configuration n × Configuration k) :=
  remove ((B n).kernel p.1) (fun Y => T (p.1,Y)) p.2

theorem removeGiven_meas (B : ∀ n, Conditional A₁ I n) (hm : Measurable T₃) :
    Measurable (removeGiven B T₃) := by
  have hh : Measurable (fun q : (Configuration n × Configuration k) × Velocity =>
      T₃ (q.1.1,insertVelocity 0 q.2 q.1.2) * (B n).kernel q.1.1 q.2) :=
    (hm.comp (measurable_fst.fst.prodMk
      ((separateFirst k).measurable.comp (measurable_fst.snd.prodMk measurable_snd)))).mul
      ((B n).joint.comp (measurable_fst.fst.prodMk measurable_snd))
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem removeGiven_bound (B : ∀ n, Conditional A₁ I n) (hb : ∀ p, ‖T₃ p‖ ≤ 1)
    (p : Configuration n × Configuration k) : ‖removeGiven B T₃ p‖ ≤ 1 :=
  remove_bound ((B n).density p.1) (F₁ := fun W => T₃ (p.1,W)) (fun _ => hb _) p.2

theorem future_step (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (hm : Measurable T₃) (hb : ∀ p, ‖T₃ p‖ ≤ 1)
    (he : Expected S.μ (fun x => velocityL1 (predict B (n+k) x) (predict B n x)) ε) :
    |(∫ x, T₃ (firstLabels n x,futureBlock n (k+1) x) ∂S.μ) -
      ∫ x, removeGiven B T₃ (firstLabels n x,futureBlock n k x) ∂S.μ| ≤ ε := by
  rw [futureBlock_test S B hm hb]
  have ht : Measurable (fun p : (ℕ → Velocity) × Velocity =>
      T₃ (firstLabels n p.1,insertVelocity 0 p.2 (futureBlock n k p.1))) :=
    hm.comp (((measurable_firstLabels n).comp measurable_fst).prodMk
      ((separateFirst k).measurable.comp
        (((futureBlock_meas n k).comp measurable_fst).prodMk measurable_snd)))
  exact unit_average_compare (predict_meas B _) (predict_density B _)
    (predict_meas B _) (predict_density B _) ht (fun _ => hb _) he

theorem future_tensor (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (he : ∀ m ≥ n, Expected S.μ (fun x => velocityL1 (predict B m x) (predict B n x)) ε)
    (hm : Measurable T₂) (hb : ∀ p, ‖T₂ p‖ ≤ 1) :
    |(∫ x, T₂ (firstLabels n x,futureBlock n k x) ∂S.μ) -
      ∫ x, tensorTest (predict B n x) (fun W => T₂ (firstLabels n x,W)) ∂S.μ| ≤ k * ε := by
  induction k with
  | zero =>
    have hh (x) := tensorTest_empty (predict B n x) (fun W => T₂ (firstLabels n x,W))
      (futureBlock n 0 x)
    simp only [hh,sub_self,abs_zero,Nat.cast_zero,zero_mul,le_refl]
  | succ k ih =>
    have hh (x) : tensorTest (predict B n x) (fun W => T₂ (firstLabels n x,W)) =
        tensorTest (predict B n x) (fun W => removeGiven B T₂ (firstLabels n x,W)) :=
      tensorTest_step (predict_density B n x)
        (hm.comp (measurable_const.prodMk measurable_id)) (fun _ => hb _)
    simp_rw [hh]
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ ε]
    exact (abs_sub_le _ _ _).trans (add_le_add
      (future_step S B hm hb (he _ (Nat.le_add_right _ _)))
      (ih (removeGiven_meas B hm) (removeGiven_bound B hb)))

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
