import FengWangKac.BoltzmannHSLwyInformation

/-! # Reversed blocks of future labels on the exchangeable sequence -/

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

/-- Order the next k labels backwards so that integrating out the last
queried velocity amounts to removing coordinate zero. -/
def reversed (n k : ℕ) : Fin k ↪ ℕ :=
  ⟨fun i => n + (k - 1 - i.val),by intro i j hij; dsimp only at hij; apply Fin.ext; omega⟩

def futureBlock (n k : ℕ) : (ℕ → Velocity) → Configuration k :=
  observeLabels (reversed n k)

theorem futureBlock_meas (n k : ℕ) : Measurable (futureBlock n k) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem futureBlock_succ (n k : ℕ) (x : ℕ → Velocity) :
    futureBlock n (k+1) x =
      insertVelocity 0 (x (n+k)) (futureBlock n k x) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [insertVelocity_same]
    rfl
  | succ i =>
    have he := insertVelocity_other 0 (x (n+k)) (futureBlock n k x) i
    rw [Fin.succAbove_zero] at he
    rw [he]
    change x (n + (k+1-1-i.succ.val)) = x (n + (k-1-i.val))
    rw [Fin.val_succ]
    congr 1
    omega

def observed (n k : ℕ) (Y : Configuration (n+k)) : Configuration n :=
  fun i => Y ⟨i,by omega⟩

def queried (n k : ℕ) (Y : Configuration (n+k)) : Configuration k :=
  fun i => Y ⟨n + (k - 1 - i.val),by omega⟩

theorem observed_meas (n k : ℕ) : Measurable (observed n k) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem queried_meas (n k : ℕ) : Measurable (queried n k) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem futureBlock_test (S : Sequence A₁) (B : ∀ n, Conditional A₁ I n)
    (hm : Measurable T₃) (hb : ∀ p, ‖T₃ p‖ ≤ 1) :
    (∫ x, T₃ (firstLabels n x,futureBlock n (k+1) x) ∂S.μ) =
      ∫ x, ∫ v, T₃ (firstLabels n x,insertVelocity 0 v (futureBlock n k x)) *
        predict B (n+k) x v ∂volume ∂S.μ := by
  let T := fun p : Configuration (n+k) × Velocity =>
    T₃ (observed n k p.1,insertVelocity 0 p.2 (queried n k p.1))
  have hh : Measurable T := hm.comp (((observed_meas n k).comp measurable_fst).prodMk
    ((separateFirst k).measurable.comp (((queried_meas n k).comp measurable_fst).prodMk measurable_snd)))
  simp_rw [futureBlock_succ n k]
  exact ((B (n+k)).test_future S le_rfl hh (fun _ => hb _)).symm

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
