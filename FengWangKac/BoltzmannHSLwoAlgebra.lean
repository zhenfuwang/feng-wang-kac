import FengWangKac.BoltzmannHSLwnIdentity

/-! # Counting interactions internal and external to the observed labels -/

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

open Finset

def outside (ι : Fin k ↪ Fin n) := (univ.map ι)ᶜ

theorem outside_iff (ι : Fin k ↪ Fin n) (j : Fin n) :
    j ∈ outside ι ↔ ∀ p, ι p ≠ j := by simp [outside]

theorem outside_card (ι : Fin k ↪ Fin n) : (outside ι).card = n-k := by
  simp [outside,Finset.card_compl]

theorem split_sum (ι : Fin k ↪ Fin n) (H : Fin n → ℝ) :
    (∑ i,H i) = (∑ p,H (ι p)) + ∑ j ∈ outside ι, H j := by
  rw [outside,← sum_map,Finset.sum_add_sum_compl]

theorem split_pairs (ι : Fin k ↪ Fin n) (A : Fin n → Fin n → ℝ)
    (B : Fin k → Fin k → ℝ) (C : Fin k → ℝ) (hs : ∀ i j, A j i = A i j)
    (hd : ∀ i, A i i = 0) (hi : ∀ p q, A (ι p) (ι q) = B p q)
    (he : ∀ p j, j ∈ outside ι → A (ι p) j = C p)
    (hz : ∀ i ∈ outside ι, ∀ j ∈ outside ι, A i j = 0) :
    pairs A = pairs B + (n-k:ℕ)*(∑ p, C p) := by
  have h₁ (p) : (∑ j,A (ι p) j) = (∑ q,B p q) + (n-k:ℕ) * C p := by
    rw [split_sum ι]
    simp_rw [hi]
    congr 1
    have hu : (∑ j ∈ outside ι,A (ι p) j) = ∑ _ ∈ outside ι,C p :=
      sum_congr rfl (he p)
    rw [hu,sum_const,nsmul_eq_mul,outside_card]
  have h₂ (i) (h : i ∈ outside ι) : (∑ j,A i j) = ∑ p,C p := by
    rw [split_sum ι,sum_eq_zero (hz i h),add_zero]
    exact sum_congr rfl fun p _ => (hs (ι p) i).trans (he p i h)
  have h₃ : (∑ i ∈ outside ι,∑ j,A i j) = (n-k:ℕ)*(∑ p,C p) := by
    have hu : (∑ i ∈ outside ι,∑ j,A i j) = ∑ _ ∈ outside ι,∑ p,C p :=
      sum_congr rfl h₂
    rw [hu,sum_const,nsmul_eq_mul,outside_card]
  have h₄ : 2*pairs B = ∑ p,∑ q,B p q :=
    twice_pairs B (fun p q => by rw [← hi,← hi,hs]) fun p => by rw [← hi,hd]
  have h₅ := twice_pairs A hs hd
  rw [split_sum ι,h₃] at h₅
  simp_rw [h₁] at h₅
  rw [sum_add_distrib,← Finset.mul_sum,← h₄] at h₅
  linarith only [h₅]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
