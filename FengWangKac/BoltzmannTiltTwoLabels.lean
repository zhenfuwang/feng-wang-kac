import FengWangKac.BoltzmannTiltDeletion

/-! # All ways in which two new labels touch a matching -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}

def arm (Q : Pair → ℝ) (τ : ℝ) (I : Finset (Fin n)) (X : Configuration n)
    (v : Velocity) :=
  ∑ k ∈ I, weightedPair n τ Q (v,X k) * bulk Q τ (I.erase k) X

def cross (Q : Pair → ℝ) (τ : ℝ) (I : Finset (Fin n)) (X : Configuration n)
    (p : Pair) :=
  ∑ k ∈ I, ∑ l ∈ I.erase k, (weightedPair n τ Q (p.1,X k) *
    weightedPair n τ Q (p.2,X l)) * bulk Q τ ((I.erase k).erase l) X

def touched (Q : Pair → ℝ) (τ : ℝ) (I : Finset (Fin n)) (X : Configuration n)
    (p : Pair) :=
  weightedPair n τ Q p * bulk Q τ I X +
    (arm Q τ I X p.1 + arm Q τ I X p.2) + cross Q τ I X p

namespace Law
variable (h : Law f Q)
include h

theorem link_weighted (τ : ℝ) (X : Configuration n) (i j : Fin n) :
    edgeWeights (weightedPair n τ Q) X (link i j) = weightedPair n τ Q (X i,X j) := by
  rcases le_total i j with he|he
  · simp [link,edgeWeights,min_eq_left he,max_eq_right he]
  simp only [link,edgeWeights,min_eq_right he,max_eq_left he,weightedPair]
  exact congrArg (_ * ·) (h.symm (X i,X j))

theorem insert_one (τ : ℝ) (hi : i ∉ I) (X : Configuration n) :
    bulk Q τ (insert i I) X = bulk Q τ I X + arm Q τ I X (X i) := by
  unfold bulk
  rw [partition_insert hi]
  simp_rw [h.link_weighted τ]
  rfl

theorem insert_arm (τ : ℝ) (hj : j ∉ I) (X : Configuration n) (x : Velocity) :
    arm Q τ (insert j I) X x = weightedPair n τ Q (x,X j) * bulk Q τ I X +
      (arm Q τ I X x + cross Q τ I X (x,X j)) := by
  unfold arm cross
  rw [sum_insert hj,erase_insert hj,← sum_add_distrib]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun k hk => ?_)
  have he : j ≠ k := fun he => hj (he ▸ hk)
  rw [erase_insert_of_ne he,h.insert_one τ (fun h => hj (mem_of_mem_erase h)),mul_add]
  refine congrArg₂ (· + ·) rfl ?_
  rw [arm,Finset.mul_sum]
  exact sum_congr rfl fun l _ => (mul_assoc _ _ _).symm

theorem insert_two (τ : ℝ) (hi : i ∉ I) (hj : j ∉ I) (hij : i ≠ j) (X : Configuration n) :
    bulk Q τ (insert i (insert j I)) X = bulk Q τ I X + touched Q τ I X (X i,X j) := by
  rw [h.insert_one τ (show i ∉ insert j I by simp [hij,hi]),h.insert_one τ hj,
    h.insert_arm τ hj,touched]
  dsimp only
  ring

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
