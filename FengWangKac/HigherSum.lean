import FengWangKac.HigherCommutator

/-!
# Summing the order-two equations

The Hessian square divided by the density satisfies a scalar parabolic
inequality. It retains half of the dissipation in the exact identity.
-/

noncomputable section
open Real Finset Set
open scoped ContDiff

namespace FengWangKac
open Bernstein Higher

theorem higherOperator_sum {g : Fin 3 → ℝ → Velocity → ℝ}
    {t : ℝ} {v : Velocity} (hs : ∀ i, ContDiff ℝ ∞ (g i t))
    (hd : ∀ i, DifferentiableAt ℝ (fun s => g i s v) t) (S : DiffusionFrame) (b : ℝ) :
    higherOperator S b (fun s x => ∑ i, g i s x) t v =
      ∑ i, higherOperator S b (g i) t v := by
  have hp : ContDiff ℝ ∞ (fun x => ∑ i, g i t x) := ContDiff.sum fun i _ => hs i
  have hq (w : Velocity) : directionalSecond (fun x => ∑ i, g i t x) v w =
      ∑ i, directionalSecond (g i t) v w := by
    have he : D w (fun x => ∑ i, g i t x) = fun x => ∑ i, D w (g i t) x :=
      funext fun x => D_sum (g := fun i => g i t) (fun i => (hs i).differentiable (by simp) x) w
    rw [directionalSecond_D hp, he,
      D_sum (g := fun i => D w (g i t))
        (fun i => (smooth_D (hs i) w).differentiable (by simp) v)]
    exact sum_congr rfl fun i _ => (directionalSecond_D (hs i) v w).symm
  have he : frameLaplacian S (fun x => ∑ i, g i t x) v = ∑ i, frameLaplacian S (g i t) v := by
    simp only [frameLaplacian, hq]
    exact sum_comm
  unfold higherOperator
  rw [deriv_fun_sum (A := fun i s => g i s v) (fun i _ => hd i), he, mul_sum,
    sum_sub_distrib, sum_sub_distrib]

namespace IsClassicalLandauSolution

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {t : ℝ}
    {A B G c : ℝ}

/-- Exact summed identity in Lemma 2.8 for m = 2. -/
theorem hessian_identity (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.Ioi 0 ×ˢ Set.univ)) (ht : 0 < t)
    (hp : ∀ x, 0 < u t x)
    (ha : regular (entries (σ t))) (ha' : ∀ q, regular (partialEntries q (entries (σ t))))
    (v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v)
      (fun s x => hessianSquare (u s) x / u s x) t v =
      -2 / u t v * secondDissipation (σ t v) (u t) v +
      2 / u t v * secondRemainder (σ t) (u t) v := by
  let g := fun (i j : Fin 3) s x => secondPartial (u s) i j x ^ 2 / u s x
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hu ht
  have hs (i j) : ContDiff ℝ ∞ (g i j t) :=
    ((smooth_D (smooth_D hf (basis j)) (basis i)).pow 2).div hf fun x => (hp x).ne'
  have hd (i j) : DifferentiableAt ℝ (fun s => g i j s v) t :=
    ((ordered_time_diff hu ht [basis i, basis j] v).pow 2).div (h.time t ht v) (hp v).ne'
  have he : (fun s x => hessianSquare (u s) x / u s x) = fun s x => ∑ i, ∑ j, g i j s x := by
    simp only [hessianSquare, sum_div, g]
  rw [he, higherOperator_sum (g := fun i s x => ∑ j, g i j s x)
    (fun i => ContDiff.sum fun j _ => hs i j)
    (fun i => DifferentiableAt.fun_sum fun j _ => hd i j)]
  unfold secondDissipation secondRemainder
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [higherOperator_sum (hs i) (hd i)]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (2 / u t v)]
  exact h.second_quotient hu ht hp ha ha' (basis i) (basis j) v

/-- Differential inequality of Lemma 2.8, with a constant independent of
the point and of all second and higher derivatives of the solution. -/
theorem hessian_inequality (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.Ioi 0 ×ˢ Set.univ)) (ht : 0 < t)
    (hb : HigherBounds A B G c (u t) (σ t)) (v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v)
      (fun s x => hessianSquare (u s) x / u s x) t v ≤
      -(secondDissipation (σ t v) (u t) v / u t v) +
      cost (Higher.factor A B G) c *
        (hessianSquare (u t) v / u t v / bracket v + bracket v ^ 3 * u t v) := by
  rw [h.hessian_identity hu ht hb.pos hb.diff hb.diff']
  have hp := hb.pos v
  have hv := bracket_pos v
  have hr := hb.remainder (smooth_space hu ht) v
  field_simp at hr ⊢
  linarith only [hr]

end IsClassicalLandauSolution
end FengWangKac
