import FengWangKac.BoltzmannHSLwoAlgebra

/-! # Collision observables commute with coordinate selection -/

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

variable {U : Rate}

theorem select_collide (ι : Fin k ↪ Fin n) (p q : Fin k) (V : Configuration n) (σ : Direction) :
    select ι (collide (ι p) (ι q) V σ) = collide p q (select ι V) σ := by
  funext r
  by_cases h : p = q <;> simp [select,collide,extract,replacePair,ι.injective.eq_iff,h]

theorem select_step (U : Rate) (ι : Fin k ↪ Fin n) (p q : Fin k)
    (P : Configuration k → ℝ) :
    Boltzmann.step U (ι p) (ι q) (P ∘ select ι) =
      Boltzmann.step U p q P ∘ select ι := by
  funext V
  simp only [Boltzmann.step,Function.comp_apply,select_collide]
  rfl

theorem outside_step (U : Rate) (hi : i ∈ outside ι) (hj : j ∈ outside ι)
    (P : Configuration k → ℝ) (V : Configuration n) :
    Boltzmann.step U i j (P ∘ select ι) V = 0 := by
  have he (σ) : select ι (collide i j V σ) = select ι V :=
    funext fun p => collide_unaffected V σ ((outside_iff ι i).mp hi p)
      ((outside_iff ι j).mp hj p)
  simp [Boltzmann.step,he]

def prepend (ι : Fin k ↪ Fin n) (hj : j ∈ outside ι) : Fin (k+1) ↪ Fin n where
  toFun := Fin.cons j ι
  inj' := by
    intro a b
    cases a using Fin.cases <;> cases b using Fin.cases
    · simp
    · simp [Ne.symm ((outside_iff ι j).mp hj _)]
    · simp [(outside_iff ι j).mp hj _]
    · simp [ι.injective.eq_iff]

def observe (k : ℕ) : Fin k ↪ Fin (k+1) := ⟨Fin.succ,Fin.succ_injective _⟩

theorem select_prepend (ι : Fin k ↪ Fin n) (hj : j ∈ outside ι)
    (P : Configuration k → ℝ) :
    (P ∘ select (observe k)) ∘ select (prepend ι hj) = P ∘ select ι := by
  funext V
  simp only [Function.comp_apply]
  apply congrArg P
  funext p
  simp [select,observe,prepend]

theorem partner_step (U : Rate) (ι : Fin k ↪ Fin n) (hj : j ∈ outside ι)
    (P : Configuration k → ℝ) (p : Fin k) :
    Boltzmann.step U (ι p) j (P ∘ select ι) =
      Boltzmann.step U p.succ 0 (P ∘ select (observe k)) ∘ select (prepend ι hj) := by
  rw [← select_step,select_prepend]
  simp [prepend]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
