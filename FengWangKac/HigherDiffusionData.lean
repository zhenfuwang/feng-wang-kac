import FengWangKac.HigherDiffusionKernel
import FengWangKac.LandauSecondCancellation
import FengWangKac.HigherBernsteinBasic

/-!
# The derivative formula in Lemma 2.7

The hypothesis on the spatial density involves only orders below m.
Each derivative through order m-1 can be moved to the density by
differentiating a translated integral. The last derivative will act on
the kernel and only introduce an integrable inverse square.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.HigherDiffusion

open Higher Bernstein

variable {m j : ℕ} {A α : ℝ} {f : Velocity → ℝ}

/-- Pointwise Gaussian envelopes on the lower derivatives of a density. -/
structure Data (m : ℕ) (A α : ℝ) (f : Velocity → ℝ) : Prop where
  lower_diff : ∀ j, j < m → ∀ J : Fin j → Fin 3, Differentiable ℝ (orderedD J f)
  scale : 0 < A
  decay : 0 < α
  bound : ∀ j, j < m → ∀ (J : Fin j → Fin 3) w,
    |orderedD J f w| ≤ A * bracket w ^ j * exp (-α * ‖w‖ ^ 2)

private theorem absorb (hα : 0 < α) (k : ℕ) :
    ∃ B > (0 : ℝ), ∀ v, bracket v ^ k * exp (-α * ‖v‖ ^ 2) ≤
      B * exp (-(α / 2) * ‖v‖ ^ 2) := by
  let r : ℝ := ((k : ℝ) + 1) / (α / 2)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r ^ k * exp (α / 2), by positivity, ?_⟩
  intro v
  have h₁ : bracket v ≤ bracket v ^ 2 := by nlinarith [bracket_ge_one v]
  have hb : bracket v ≤ r * exp (bracket v ^ 2 / r) :=
    h₁.trans ((div_le_iff₀' hr).mp (by linarith only [add_one_le_exp (bracket v ^ 2 / r)]))
  have hbk : bracket v ^ k ≤ r ^ k * exp (α / 2 * bracket v ^ 2) := by
    refine (pow_le_pow_left₀ (bracket_pos v).le hb k).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg hr.le _)
    rw [← mul_div_assoc, div_le_iff₀ hr]
    unfold r
    rw [mul_comm (α / 2), mul_assoc, mul_div_cancel₀ _ (by positivity)]
    linarith only [sq_nonneg (bracket v)]
  refine (mul_le_mul_of_nonneg_right hbk (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, bracket_sq]
  congr 2
  ring

theorem moment (hA : 0 < A) (hα : 0 < α) (j r : ℕ) :
    ∃ B > (0 : ℝ), ∀ {m : ℕ} {f : Velocity → ℝ}, Data m A α f → j < m →
    ∀ (J : Fin j → Fin 3) w, ‖orderedD J f w‖ * bracket w ^ r ≤
      B * exp (-(α / 2) * ‖w‖ ^ 2) := by
  obtain ⟨B,hB,hb⟩ := absorb hα (j+r)
  refine ⟨A * B, by positivity, ?_⟩
  intro m f h hj J w
  rw [Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (h.bound j hj J w) (pow_nonneg (bracket_pos w).le _)).trans ?_
  have he := mul_le_mul_of_nonneg_left (hb w) hA.le
  rw [pow_add] at he
  linarith only [he]

theorem Data.weight (h : Data m A α f) (hj : j < m) (J : Fin j → Fin 3) :
    ∃ B : ℝ, FluxWeight (orderedD J f) B (α / 2) := by
  obtain ⟨B,hB,hb⟩ := moment h.scale h.decay j 2
  exact ⟨B,(h.lower_diff j hj J).continuous.aestronglyMeasurable,
    hB.le, half_pos h.decay, ae_of_all _ (hb h hj J)⟩

theorem Data.integrable (h : Data m A α f) (hj : j < m) (J : Fin j → Fin 3) :
    Integrable (orderedD J f) := by
  obtain ⟨_,hw⟩ := h.weight hj J
  exact hw.integrable

private theorem fderiv_bound {v : Velocity} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, ‖D (basis i) f v‖ ≤ B) : ‖fderiv ℝ f v‖ ≤ 3 * B := by
  have he (i : Fin 3) : ‖gradient f v i‖ ≤ B := by
    have hi := hb i
    rw [← gradient_inner] at hi
    simpa only [basis, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      using hi
  have hn : ‖gradient f v‖ = ‖fderiv ℝ f v‖ := (toDual ℝ Velocity).symm.norm_map _
  rw [← hn]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (he i) 2)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  nlinarith [sq_nonneg B]

theorem Data.gradient (h : Data m A α f) (hj : j+1 < m) (J : Fin j → Fin 3) :
    ∃ B > (0 : ℝ), ∀ w, ‖fderiv ℝ (orderedD J f) w‖ ≤ B * exp (-(α / 2) * ‖w‖ ^ 2) := by
  obtain ⟨B,hB,hb⟩ := moment h.scale h.decay (j+1) 0
  refine ⟨3 * B, by positivity, fun w => ?_⟩
  rw [mul_assoc]
  refine fderiv_bound (by positivity) fun i => ?_
  simpa only [orderedD_cons, pow_zero, mul_one] using hb h hj (Fin.cons i J) w

theorem Data.transfer (h : Data m A α f) (hj : j < m) (J : Fin j → Fin 3) (p : Velocity) :
    orderedD J (fun x => landauQuadratic f x p) =
      fun x => landauQuadratic (orderedD J f) x p := by
  induction j with
  | zero => simp only [orderedD_zero]
  | succ j ih =>
    have hj' : j < m := by omega
    obtain ⟨_,hw⟩ := h.weight hj' (Fin.tail J)
    obtain ⟨B,hB,hb⟩ := h.gradient hj (Fin.tail J)
    rw [← Fin.cons_self_tail J, orderedD_cons, ih hj', orderedD_cons]
    funext v
    exact hw.landau_derivative_transfer
      (h.lower_diff j hj' (Fin.tail J)) hB.le hb v p _

theorem Data.regular (h : Data m A α f) (hj : j < m) (J : Fin j → Fin 3) (p : Velocity) :
    Differentiable ℝ (orderedD J (fun x => landauQuadratic f x p)) := by
  obtain ⟨_,hw⟩ := h.weight hj J
  rw [h.transfer hj J]
  exact fun x => (hw.landau_hasFDerivAt x p).differentiableAt

theorem Data.formula (h : Data m A α f) (hj : j < m) (J : Fin j → Fin 3)
    (i : Fin 3) (p v : Velocity) :
    orderedD (Fin.cons i J) (fun x => landauQuadratic f x p) v =
      ∫ w, orderedD J f w * D (basis i) (landauKernel p) (v-w) := by
  obtain ⟨_,hw⟩ := h.weight hj J
  rw [orderedD_cons, h.transfer hj J]
  exact hw.landau_fderiv_apply v p _

end FengWangKac.HigherDiffusion
