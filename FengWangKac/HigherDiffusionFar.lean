import FengWangKac.HigherDiffusionData

/-!
# Repeated integration by parts for the far kernel

The cutoff removes the singularity before the higher derivatives are
moved back to the kernel. Integrability on the whole space justifies
each integration by parts without a boundary term.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.HigherDiffusion

open Higher Bernstein

variable {r j : ℕ} {A α : ℝ} {f g : Velocity → ℝ}

theorem Tail.product_integrable (h : Tail r g) (hf : Integrable f) (v : Velocity) :
    Integrable (fun w => f w * g (v-w)) := by
  obtain ⟨B,_,hb⟩ := h.bound
  have hc : Continuous (fun w => g (v - w)) :=
    h.smooth.continuous.comp (continuous_const.sub continuous_id)
  refine (hf.norm.mul_const B).mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  filter_upwards with w
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (bracket_ge_one (v-w)))).trans
      (hb _)) (norm_nonneg _)

theorem Tail.transfer (h : Tail r g) (hf : Differentiable ℝ f) (hi : Integrable f)
    (v q : Velocity) (hj : Integrable (D q f)) :
    (∫ w, D q f w * g (v-w)) = ∫ w, f w * D q g (v-w) := by
  let G := fun w => g (v-w)
  have hd := h.smooth.differentiable (by simp)
  have hg : Differentiable ℝ G := hd.comp (differentiable_const v |>.sub differentiable_id)
  have he (w) : fderiv ℝ G w q = -D q g (v-w) := by
    have h₁ := (hd (v-w)).hasFDerivAt.comp w
      ((hasFDerivAt_const (𝕜 := ℝ) v w).sub (hasFDerivAt_id w))
    change fderiv ℝ (g ∘ HSub.hSub v) w q = _
    rw [h₁.fderiv]
    simp [D]
  have h₁ : Integrable (fun w => f w * fderiv ℝ G w q) := by
    simp_rw [he, mul_neg]
    exact ((h.derivative q).product_integrable hi v).neg
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := f) (g := G) (v := q)
    (h.product_integrable hj v) h₁ (h.product_integrable hi v) hf hg
  simp_rw [he, mul_neg, integral_neg, neg_inj] at H
  exact H.symm

theorem Tail.move (h : Tail r g) (J : Fin j → Fin 3) :
    ∃ K : Velocity → ℝ, Tail (r+j) K ∧
      ∀ {m : ℕ} {A α : ℝ} {f : Velocity → ℝ}, Data m A α f → j < m → ∀ v,
        (∫ w, orderedD J f w * g (v-w)) = ∫ w, f w * K (v-w) := by
  induction j generalizing r g with
  | zero => exact ⟨g, h, by intros; simp only [orderedD_zero]⟩
  | succ j ih =>
    obtain ⟨K,hK,he⟩ := ih (h.derivative (basis (J 0))) (Fin.tail J)
    refine ⟨K, by rwa [show r + (j+1) = r+1+j by omega], ?_⟩
    intro m A α f hf hj v
    have hi := hf.integrable hj J
    rw [← Fin.cons_self_tail J, orderedD_cons] at hi ⊢
    exact (h.transfer ((orderedD_smooth hf.smooth _).differentiable (by simp))
      (hf.integrable (by omega) (Fin.tail J)) v _ hi).trans (he hf (by omega) v)

theorem weighted_integral {u : Velocity → ℝ} {v : Velocity} {a : ℝ}
    (h : Integrable g) (hh : ∀ᵐ w ∂volume, ‖u w‖ * bracket v ^ r ≤ a * g w) :
    |∫ w, u w| * bracket v ^ r ≤ a * ∫ w, g w := by
  have hp := pow_nonneg (bracket_pos v).le r
  rw [← abs_of_nonneg hp, ← abs_mul, ← integral_mul_const, ← Real.norm_eq_abs,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h.const_mul a) ?_
  filter_upwards [hh] with w hw
  rwa [norm_mul, Real.norm_of_nonneg hp]

private theorem bracket_product (v w : Velocity) :
    bracket v ≤ 2 * bracket (v-w) * bracket w := by
  have h₁ := le_mul_of_one_le_right (bracket_pos (v-w)).le (bracket_ge_one w)
  have h₂ := le_mul_of_one_le_left (bracket_pos w).le (bracket_ge_one (v-w))
  linarith only [h₁, h₂, norm_le_bracket (v-w), bracket_le_dist_add v w]

theorem Tail.convolution_bound (h : Tail r g) (hA : 0 < A) (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ {m : ℕ} {f : Velocity → ℝ}, Data m A α f → 0 < m → ∀ v,
      |∫ w, f w * g (v-w)| * bracket v ^ r ≤ C := by
  obtain ⟨B,hB,hb⟩ := h.bound
  obtain ⟨M,hM,hm⟩ := moment hA hα 0 r
  let a := 2 ^ r * B * M
  let G := fun w : Velocity => exp (-(α / 2) * ‖w‖ ^ 2)
  refine ⟨|a * ∫ w, G w| + 1, by positivity, ?_⟩
  intro m f hf hj v
  refine le_trans ?_ ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine weighted_integral (gaussian_integrable_velocity (half_pos hα)) ?_
  filter_upwards with w
  have hw := hm hf hj (fun _ => 0) w
  rw [orderedD_zero] at hw
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos v).le
    (bracket_product v w) r) (by positivity : 0 ≤ ‖f w‖ * ‖g (v-w)‖)).trans ?_
  have hp := bracket_pos w
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul (hb (v-w)) hw (by positivity) hB.le) (by positivity : (0:ℝ) ≤ 2 ^ r)
  simp only [mul_pow, a, G]
  linarith only [he]

end FengWangKac.HigherDiffusion
