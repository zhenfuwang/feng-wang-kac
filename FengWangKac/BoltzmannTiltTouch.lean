import FengWangKac.BoltzmannTiltTwoLabels

/-! # Separating the unchanged configuration from a collision increment -/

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

theorem arm_congr (he : ∀ k ∈ I, X k = Y k) (Q : Pair → ℝ) (τ : ℝ) (x : Velocity) :
    arm Q τ I X x = arm Q τ I Y x := by
  refine sum_congr rfl fun k hk => ?_
  rw [he _ hk,bulk_congr (fun _ h => he _ (mem_of_mem_erase h))]

theorem touched_congr (he : ∀ k ∈ I, X k = Y k) (Q : Pair → ℝ) (τ : ℝ) (p : Pair) :
    touched Q τ I X p = touched Q τ I Y p := by
  rw [touched,touched,bulk_congr he,arm_congr he,arm_congr he]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_)
  rw [he _ hk,he _ (mem_of_mem_erase hl),
    bulk_congr (fun _ h => he _ (mem_of_mem_erase (mem_of_mem_erase h)))]

def others (i j : Fin n) := Finset.univ \ ends (i,j)

theorem mem_others : k ∈ others i j ↔ k ≠ i ∧ k ≠ j := by simp [others,ends]

theorem insert_others (i j : Fin n) : insert i (insert j (others i j)) = Finset.univ := by
  ext k
  simp only [Finset.mem_insert,mem_others,Finset.mem_univ,iff_true]
  tauto

namespace Law
variable (h : Law f Q)
include h

theorem touched_order (τ : ℝ) (hi : i ∉ I) (hj : j ∉ I) (hij : i ≠ j)
    (X : Configuration n) :
    touched Q τ I X (X i,X j) = touched Q τ I X (X j,X i) := by
  apply add_left_cancel (a := bulk Q τ I X)
  rw [← h.insert_two τ hi hj hij,← h.insert_two τ hj hi hij.symm,Finset.insert_comm]

theorem touched_eq (τ : ℝ) (hij : i ≠ j) (X : Configuration n) :
    bulk Q τ Finset.univ X = remainder Q τ i j X + touched Q τ (others i j) X (X i,X j) := by
  simpa only [insert_others] using h.insert_two τ
    (I := others i j) (by simp [mem_others]) (by simp [mem_others]) hij X

theorem touched_pair (τ : ℝ) (hij : i ≠ j) (he : ∀ k ∈ others i j, Y k = X k) :
    touched Q τ (others i j) X (Y i,Y j) + touched Q τ (others i j) X (Y j,Y i) =
      2 * (bulk Q τ Finset.univ Y - remainder Q τ i j X) := by
  rw [← touched_congr he,← touched_congr he,← h.touched_order τ
    (by simp [mem_others]) (by simp [mem_others]) hij Y,h.touched_eq τ hij Y]
  have hr : remainder Q τ i j Y = remainder Q τ i j X := bulk_congr he _ _
  rw [hr]
  ring

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
