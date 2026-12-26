import FengWangKac.LogFloorMaximum
import FengWangKac.LogFloorBall

/-!
# A time-independent floor using just an upper Gaussian and mass

This argument gives a second route through Section 2.1. It does not
use long-time relaxation of the one-particle flow.
-/

noncomputable section
open Real MeasureTheory Set
open scoped ContDiff

namespace FengWangKac

private theorem denominator_weight {A α : ℝ} {f : Velocity → ℝ} (hA : 0 < A)
    (hα : 0 < α) (hp : ∀ x, 0 < f x) (hf : Continuous f)
    (hu : ∀ᵐ x ∂volume, f x ≤ A * exp (-α * ‖x‖ ^ 2)) (v : Velocity) :
    2 ≤ bernsteinY (2 + log A) f v ∧
    min 1 α * bracket v ^ 2 ≤ bernsteinY (2 + log A) f v ∧
    f v * bracket v ^ 3 ≤ A * (exp (α / 2) / (α / 2)) ^ 2 := by
  have hg : Continuous (fun x : Velocity => A * exp (-α * ‖x‖ ^ 2)) := by fun_prop
  have h : f v ≤ A * exp (-α * ‖v‖ ^ 2) := by
    have hd := Measure.dense_of_ae hu v
    rwa [(isClosed_le hf hg).closure_eq] at hd
  have hl := log_le_log (hp v) h
  rw [log_mul hA.ne' (exp_pos _).ne',log_exp] at hl
  refine ⟨?_,?_,?_⟩
  · unfold bernsteinY
    linarith only [hl,mul_nonneg hα.le (sq_nonneg ‖v‖)]
  · rw [bernsteinY,bracket_sq]
    linarith only [hl,min_le_left (1 : ℝ) α,
      mul_le_mul_of_nonneg_right (min_le_right 1 α) (sq_nonneg ‖v‖)]
  · have ha := half_pos hα
    have hb : bracket v ^ 2 ≤ exp (α / 2 * bracket v ^ 2) / (α / 2) := by
      rw [le_div_iff₀ ha]
      linarith only [add_one_le_exp (α / 2 * bracket v ^ 2)]
    have hv := bracket_pos v
    have hx : bracket v ^ 3 ≤ (exp (α / 2 * bracket v ^ 2) / (α / 2)) ^ 2 := by
      refine le_trans ?_ (pow_le_pow_left₀ (sq_nonneg _) hb 2)
      rw [← pow_mul]
      exact pow_le_pow_right₀ (bracket_ge_one v) (by decide)
    refine (mul_le_mul h hx (by positivity) (by positivity)).trans_eq ?_
    rw [div_pow, div_pow (exp (α / 2)), ← mul_div_assoc, ← mul_div_assoc, mul_assoc A,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← exp_add, bracket_sq]
    rw [show -α * ‖v‖ ^ 2 + ↑(2 : ℕ) * (α / 2 * (1 + ‖v‖ ^ 2)) = ↑(2 : ℕ) * (α / 2) by
      norm_num; ring]

theorem unitBall_floor_of_upper_first (J : ℝ) {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ d > (0 : ℝ), ∀ {a : InitialBounds}, a.L₁ = J →
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → (∫ v, u t v) = 1) →
      (∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      ∀ t, 0 ≤ t → ∀ v, ‖v‖ ≤ 1 → d ≤ u t v := by
  obtain ⟨C,hC,c,hc,he⟩ := landau_anisotropic_of_gaussian hA hα
  let R := A * (exp (α / 2) / (α / 2)) ^ 2
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨K,hK,hk⟩ := double_log_maximum_first J (2 + log A) hC hc hR (lt_min zero_lt_one hα)
  obtain ⟨d,hd,hb⟩ := unitBall_floor_of_double_log hα hK A (2 + log A)
  refine ⟨d,hd,?_⟩
  intro a heq
  subst J
  intro u σ hi h hs hscore hm hu
  have hp := h.positive hi hA hα hu
  have hcont (t) (ht : 0 ≤ t) : Continuous (u t) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.continuous
    · exact (h.space t ht).continuous
  have hw (t) (ht : 0 ≤ t) := denominator_weight hA hα (hp t ht) (hcont t ht) (hu t ht)
  have hz := hk rfl u σ hi h hs hscore hp (fun t ht v => (hw t ht v).1)
    (fun v => (hw 0 le_rfl v).2.1)
    (fun t ht => he _ (h.nonneg t ht.le) (hm t ht.le) (hu t ht.le))
    (fun t ht v => (hw t ht.le v).2.2)
  intro t ht
  refine hb _ (hp t ht) (hm t ht) (hu t ht) ?_ (fun v => (hw t ht v).1) (hz t ht)
  rcases ht.eq_or_lt with rfl | ht
  · exact hi.log_diff
  · exact ((h.space t ht).differentiable (by simp)).log fun v => (hp t ht.le v).ne'

theorem unitBall_floor_of_upper (a : InitialBounds) {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ d > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → (∫ v, u t v) = 1) →
      (∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      ∀ t, 0 ≤ t → ∀ v, ‖v‖ ≤ 1 → d ≤ u t v := by
  obtain ⟨d,hd,h⟩ := unitBall_floor_of_upper_first a.L₁ hA hα
  exact ⟨d,hd,h rfl⟩

end FengWangKac
