import FengWangKac.OrderedInitialProduct

/-!
# Controlling differences of the highest first derivatives

The perturbed frame contributes a product of two first differences,
which is quadratic in the step. Ellipticity controls the remaining
second difference by the square root of the coupled dissipation.
-/

noncomputable section
open Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein Ordered
open InitialDifference (diff)

variable {k : ℕ} {K R c D : ℝ} {x h : Velocity} {f : Velocity → ℝ}
  {S : Velocity → DiffusionFrame} {b : DiffusionFrame}

def line (g : Velocity → ℝ) (x h : Velocity) (s q : Velocity) :=
  ⟪gradient g (x+h),s+q⟫_ℝ + ⟪gradient g (x-h),s-q⟫_ℝ - 2*⟪gradient g x,s⟫_ℝ

def diss (k : ℕ) (f : Velocity → ℝ) (s b : DiffusionFrame) (x h : Velocity) :=
  ∑ I : Index k, ∑ j, line (orderedD I f) x h (s j) (b j) ^ 2

theorem diss_nonneg (k f s b x h) : 0 ≤ diss k f s b x h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem frame_norm {p : Velocity} {s : DiffusionFrame} {B : ℝ}
    (hc : 0 < c) (he : c * ‖p‖^2 ≤ frameQuadratic s p)
    (hb : 0 ≤ B) (h : ∀ i, |⟪p,s i⟫_ℝ| ≤ B) :
    ‖p‖ ≤ √(3 / c) * B := by
  have hx : frameQuadratic s p ≤ 3*B^2 := by
    calc
      _ ≤ ∑ _ : Fin 3, B^2 := sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = _ := by simp
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ √(3 / c) * B)
  rw [mul_pow,sq_sqrt (by positivity),div_mul_eq_mul_div]
  exact (le_div_iff₀' hc).mpr (he.trans hx)

def dissCost (K c D : ℝ) := 9*K + √(3/c) * (1 + 18*K*√D)

namespace DifferenceData
variable (d : DifferenceData k K R f S)
include d

theorem gradient_jump (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1) (I : Index k) :
    ‖gradient (orderedD I f) (x+h) - gradient (orderedD I f) (x-h)‖ ≤ 18*K*‖h‖ := by
  rw [show 18*K*‖h‖ = 3*(3*K*‖h‖+3*K*‖h‖) by ring]
  refine coordinate_bound fun i => ?_
  have hi := d.shift hx hh (i::List.ofFn I) (by simp)
  rw [inner_sub_left,gradient_inner,gradient_inner]
  exact abs_sub_le _ (D (basis i) (orderedD I f) x) _ |>.trans
    (add_le_add hi.plus (by rw [abs_sub_comm]; exact hi.minus))

theorem high_difference (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1) (hc : 0 < c)
    (he : ∀ p, c * ‖p‖^2 ≤ frameQuadratic (S x) p)
    (hD : 0 < D) (hb : frameTrace b ≤ D*‖h‖^2)
    (I : Word) (hi : I.length = k+1) :
    |diff (partialD I f) x h| ≤
      dissCost K c D * (‖h‖^2 + √(diss k f (S x) b x h)) := by
  obtain _ | ⟨i,J⟩ := I
  · simp at hi
  have hj : J.length = k := by simpa using hi
  subst k
  let g := orderedD J.get f
  let p := gradient g (x+h) + gradient g (x-h) - 2 • gradient g x
  let Z := diss J.length f (S x) b x h
  have hZ : 0 ≤ Z := diss_nonneg _ _ _ _ _ _
  have hK := d.pos
  have hs (j : Fin 3) : |line g x h (S x j) (b j)| ≤ √Z := by
    rw [← Real.sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    exact (single_le_sum (f := fun j => line g x h (S x j) (b j) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun I => ∑ j, line (orderedD I f) x h (S x j) (b j) ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ J.get))
  have hb' (j) : ‖b j‖ ≤ √D * ‖h‖ := by
    apply le_of_sq_le_sq _ (by positivity : 0 ≤ √D * ‖h‖)
    rw [mul_pow,sq_sqrt hD.le]
    exact (single_le_sum (f := fun i => ‖b i‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans hb
  have h₁ (j) : |⟪p,S x j⟫_ℝ| ≤ (1+18*K*√D)*(‖h‖^2+√Z) := by
    have hlin : ⟪p,S x j⟫_ℝ = line g x h (S x j) (b j) -
        ⟪gradient g (x+h)-gradient g (x-h),b j⟫_ℝ := by
      simp only [p,line,inner_sub_left,inner_add_left,inner_add_right,inner_sub_right,
        two_smul]
      ring
    rw [hlin]
    refine (abs_sub _ _).trans ((add_le_add (hs j) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (d.gradient_jump hx hh J.get) (hb' j) (norm_nonneg _) (by positivity)))).trans ?_)
    linarith only [sq_nonneg ‖h‖,show 0 ≤ K*√D*√Z by positivity]
  have h₂ := frame_norm hc (he p) (by positivity) h₁
  have h₃ : diff (partialD (i::J) f) x h = ⟪p,basis i⟫_ℝ := by
    simp only [p,g,orderedD_get,inner_sub_left,inner_add_left,two_smul,gradient_inner,diff,HigherBernstein.cons]
    ring
  rw [h₃]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_basis,mul_one]
  refine h₂.trans ?_
  rw [← mul_assoc,dissCost]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end DifferenceData
end FengWangKac.OrderedInitial
