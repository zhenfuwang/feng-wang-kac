import FengWangKac.SharpCommonFirst
import FengWangKac.SharpCommonTaylor

/-! # Derivatives along the common-translation subspace -/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open Higher HigherBernstein Bernstein

variable {n : ℕ} {F : Configuration n → ℝ}

def vary (F : Configuration n → ℝ) (V : Configuration n) (w : Velocity) := F (shift w V)

def joint (I : Word) (F : Configuration n → ℝ) (V : Configuration n) :=
  partialD I (vary F V) 0

@[simp] theorem joint_nil (F : Configuration n → ℝ) : joint [] F = F := by
  funext V
  have he : shift 0 V = V := by funext i; simp [shift_apply]
  simp [joint,vary,he]

theorem partial_add (I : Word) (f : Velocity → ℝ) (w x : Velocity) :
    partialD I (fun y => f (y+w)) x = partialD I f (x+w) := by
  induction I generalizing x with
  | nil => rfl
  | cons i I ih =>
    rw [HigherBernstein.cons,HigherBernstein.cons,show partialD I (fun y => f (y+w)) = fun y => partialD I f (y+w)
      from funext ih]
    simp only [D,fderiv_comp_add_right]

theorem joint_shift (I : Word) (F : Configuration n → ℝ) (V : Configuration n)
    (w : Velocity) : joint I F (shift w V) = partialD I (vary F V) w := by
  have he : vary F (shift w V) = fun x => vary F V (x+w) := by
    funext x
    unfold vary
    congr 1
    funext i
    simp [shift_apply,add_assoc,add_comm x]
  rw [joint,he,partial_add,zero_add]

theorem joint_append (I J : Word) (F : Configuration n → ℝ) :
    joint (I ++ J) F = joint I (joint J F) := by
  funext V
  have he : vary (joint J F) V = partialD J (vary F V) := funext (joint_shift J F V)
  rw [joint,joint,he,Ordered.derivative_append]

structure RegularInitial (F : Configuration n → ℝ) : Prop where
  smooth : ∀ V, ContDiff ℝ ∞ (vary F V)
  cont : ∀ I, Continuous (joint I F)
  decay : ∀ I, GaussMajor (joint I F)

theorem RegularInitial.derivative (h : RegularInitial F) (I : Word) :
    RegularInitial (joint I F) := by
  refine ⟨fun V => ?_,fun J => ?_,fun J => ?_⟩
  · rw [show vary (joint I F) V = partialD I (vary F V) from funext (joint_shift I F V)]
    exact HigherBernstein.smooth (h.smooth V) I
  · rw [← joint_append]
    exact h.cont _
  rw [← joint_append]
  exact h.decay _

theorem uniform_decay {ι : Type} [Fintype ι] {f : ι → Configuration n → ℝ}
    (h : ∀ i, GaussMajor (f i)) :
    ∃ c > (0:ℝ), ∃ A > (0:ℝ), ∀ i V w, ‖w‖ ≤ 1 →
      |f i (shift w V)| ≤ A * bell c V := by
  classical
  have hu (s : Finset ι) :
      ∃ c > (0:ℝ), ∃ A > (0:ℝ), ∀ i ∈ s, ∀ V, |f i V| ≤ A * bell c V := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,1,zero_lt_one,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨c,hc,A,hA,ha⟩ := ih
      obtain ⟨d,hd,B,hB,hb⟩ := h i
      refine ⟨_,lt_min hc hd,_,add_pos hA hB,fun j hj V => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hb V).trans <| mul_le_mul (le_add_of_nonneg_left hA.le)
          (bell_anti (min_le_right _ _) V) (bell_pos _ V).le (by positivity)
      exact (ha j hj V).trans <| mul_le_mul (le_add_of_nonneg_right hB.le)
        (bell_anti (min_le_left _ _) V) (bell_pos _ V).le (by positivity)
  obtain ⟨c,hc,A,hA,ha⟩ := hu univ
  refine ⟨_,half_pos hc,A * Real.exp (c*1^2)^n,by positivity,fun i V w hw => ?_⟩
  rw [mul_assoc]
  exact (ha i (mem_univ i) _).trans (mul_le_mul_of_nonneg_left (bell_shift hc V hw) hA.le)

end FengWangKac.Sharp.Common
