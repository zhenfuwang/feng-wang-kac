import FengWangKac.HigherBernsteinLeibniz

/-!
# Exact identity for the weighted derivative norm at every order

Apply the quotient identity before summing. All words of the chosen
length enter with equal multiplicity, including repeated coordinates.
-/

noncomputable section
open Real Finset Set
open scoped ContDiff

namespace FengWangKac
open Higher Bernstein HigherBernstein

def orderedRemainder (m : ℕ) (σ : Velocity → DiffusionFrame) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ I : Fin m → Fin 3, orderedD I f v * remainder (entries σ) f (List.ofFn I) v

namespace HigherBernstein

variable {ι : Type} [Fintype ι]

private theorem D_finite {f : ι → Velocity → ℝ} {v : Velocity}
    (hf : ∀ i, DifferentiableAt ℝ (f i) v) (p : Velocity) :
    D p (fun y => ∑ i, f i y) v = ∑ i, D p (f i) v := by
  unfold D
  rw [fderiv_fun_sum (fun i _ => hf i)]
  simp

theorem operator_sum {g : ι → ℝ → Velocity → ℝ}
    {t : ℝ} {v : Velocity} (hs : ∀ i, ContDiff ℝ ∞ (g i t))
    (hd : ∀ i, DifferentiableAt ℝ (fun s => g i s v) t) (S : DiffusionFrame) (b : ℝ) :
    higherOperator S b (fun s x => ∑ i, g i s x) t v =
      ∑ i, higherOperator S b (g i) t v := by
  have hp : ContDiff ℝ ∞ (fun x => ∑ i, g i t x) := ContDiff.sum fun i _ => hs i
  have hq (w : Velocity) : directionalSecond (fun x => ∑ i, g i t x) v w =
      ∑ i, directionalSecond (g i t) v w := by
    have he : D w (fun x => ∑ i, g i t x) = fun x => ∑ i, D w (g i t) x :=
      funext fun x => D_finite (f := fun i => g i t) (fun i => (hs i).differentiable (by simp) x) w
    rw [directionalSecond_D hp, he,
      D_finite (f := fun i => D w (g i t))
        (fun i => (smooth_D (hs i) w).differentiable (by simp) v)]
    exact sum_congr rfl fun i _ => (directionalSecond_D (hs i) v w).symm
  have he : frameLaplacian S (fun x => ∑ i, g i t x) v = ∑ i, frameLaplacian S (g i t) v := by
    simp only [frameLaplacian, hq]
    exact sum_comm
  unfold higherOperator
  rw [deriv_fun_sum (A := fun i s => g i s v) (fun i _ => hd i), he, mul_sum,
    sum_sub_distrib, sum_sub_distrib]

end HigherBernstein

namespace IsClassicalLandauSolution

variable {m : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {t : ℝ}

theorem ordered_commutator (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.Ioi 0 ×ˢ Set.univ)) (ht : 0 < t)
    (ha : Regular m (entries (σ t))) (I : Fin m → Fin 3) (v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v) (fun s => orderedD I (u s)) t v =
      remainder (entries (σ t)) (u t) (List.ofFn I) v := by
  have hd : deriv (fun s => orderedD I (u s) v) t =
      orderedD I (fun x => frameLaplacian (σ t x) (u t) x + 8 * π * u t x ^ 2) v :=
    h.ordered_equation hu ht ((List.ofFn I).map basis) v
  rw [higherOperator,hd,leibniz (f := u t) ha (smooth_space hu ht)]
  ring

/-- The unabsorbed identity in Lemma 2.8, for any derivative order. -/
theorem ordered_identity (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.Ioi 0 ×ˢ Set.univ)) (ht : 0 < t)
    (hp : ∀ v, 0 < u t v) (ha : Regular m (entries (σ t))) (v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v)
      (fun s x => orderedSquare m (u s) x / u s x) t v =
      -2 / u t v * orderedDissipation m (σ t v) (u t) v +
      2 / u t v * orderedRemainder m (σ t) (u t) v := by
  let g (I : Fin m → Fin 3) (s : ℝ) (x : Velocity) := orderedD I (u s) x ^ 2 / u s x
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hu ht
  have hs (I) : ContDiff ℝ ∞ (g I t) :=
    ((orderedD_smooth hf I).pow 2).div hf fun x => (hp x).ne'
  have hd (I) : DifferentiableAt ℝ (fun s => g I s v) t :=
    ((ordered_time_diff hu ht ((List.ofFn I).map basis) v).pow 2).div
      (h.time t ht v) (hp v).ne'
  have he : (fun s x => orderedSquare m (u s) x / u s x) = fun s x => ∑ I, g I s x := by
    simp only [orderedSquare, sum_div, g]
  rw [he,operator_sum hs hd,orderedDissipation,orderedRemainder,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_assoc (2 / u t v),← h.ordered_commutator hu ht ha I]
  exact h.ordered_quotient hu ht hp ((List.ofFn I).map basis) v

end IsClassicalLandauSolution
end FengWangKac
