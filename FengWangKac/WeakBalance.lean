import FengWangKac.EntropyBalance
import FengWangKac.FluxRewritePair

/-!
# Weak spatial identity for the relative entropy calculation

Use the distributional particle score twice for each unordered pair.
The integrable error in the pointwise dissipation expansion then has
zero integral. No classical derivative of the particle density is used.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {F : Configuration N → ℝ}
  {P : Configuration N → Configuration N} {K G H : ℝ}

def directedRemainder (f : Velocity → ℝ) (F : Configuration N → ℝ)
    (P : Configuration N → Configuration N) (i j : Fin N) (V : Configuration N) : ℝ :=
  directedDefect f (V i) (V j) * F V + ⟪P V i, collisionFlux f (V i) (V j)⟫_ℝ * F V

theorem HasWeakRelativeScore.remainder_zero (hP : HasWeakRelativeScore F f P)
    (hs : Function.support F ⊆ lowEnergy K N)
    (hg : ContDiff ℝ 1 (logGradient f)) (h : FluxBounds f G H)
    (hi : ∀ i j : Fin N, i ≠ j → Integrable (fun V => directedDefect f (V i) (V j) * F V)) :
    Integrable (remainderDensity f F P) ∧ (∫ V, remainderDensity f F P V) = 0 := by
  have hd (i j : Fin N) (hne : i ≠ j) :
      Integrable (directedRemainder f F P i j) ∧ (∫ V, directedRemainder f F P i j V) = 0 := by
    have h₁ := hi i j hne
    have h₂ := hP.integrable_collision hs h i j
    refine ⟨h₁.add h₂, ?_⟩
    unfold directedRemainder
    rw [integral_add h₁ h₂, hP.directed hs hg h hne h₁, neg_add_cancel]
  let p := fun (i j : Fin N) (V : Configuration N) => pairRemainder f V (P V) i j * F V
  have hp (i j : Fin N) (hne : i ≠ j) : Integrable (p i j) ∧ (∫ V, p i j V) = 0 := by
    have he : p i j = fun V => directedRemainder f F P i j V + directedRemainder f F P j i V := by
      funext V
      unfold p directedRemainder pairRemainder pairDefect
      rw [inner_sub_left, collisionFlux_swap f (V i) (V j), inner_neg_right]
      ring
    obtain ⟨ii, zi⟩ := hd i j hne
    obtain ⟨ij, zj⟩ := hd j i hne.symm
    rw [he]
    exact ⟨ii.add ij, by rw [integral_add ii ij, zi, zj, add_zero]⟩
  have hi' (i : Fin N) : Integrable (fun V => ∑ j ∈ Ioi i, p i j V) :=
    integrable_finset_sum _ fun j hj => (hp i j (mem_Ioi.mp hj).ne).1
  have eq : remainderDensity f F P =
      fun V => (∑ i, ∑ j ∈ Ioi i, p i j V) / (N : ℝ) ^ 2 := by
    funext V
    simp only [remainderDensity, sum_mul, p]
  rw [eq]
  refine ⟨(integrable_finset_sum _ (fun i _ => hi' i)).div_const _, ?_⟩
  rw [integral_div, integral_finset_sum _ (fun i _ => hi' i)]
  suffices (∑ i, ∫ V, ∑ j ∈ Ioi i, p i j V) = 0 by rw [this, zero_div]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_finset_sum _ (fun j hj => (hp i j (mem_Ioi.mp hj).ne).1)]
  exact sum_eq_zero fun j hj => (hp i j (mem_Ioi.mp hj).ne).2

end FengWangKac
