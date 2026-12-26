import FengWangKac.ShortLogIBP
import FengWangKac.RelaxationTail

/-! # Short-time estimates for the logarithmic equation with uniform constants -/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.ShortLog

theorem uniform_lower {L : ℝ} (hL : 0 < L) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 < t → t ≤ 1/(64*π*L) → lower (u t) c C := by
  obtain ⟨A,hA,α,hα,hg⟩ := LocalLandauInputs.short_gaussian hL
  obtain ⟨C,hC,c,hc,ha⟩ := LocalLandauInputs.coefficients_of_initial_upper hL
  let K := A * exp (α / 3) / (α / 3)
  let b := 2 * (α / 3)
  let D := 4 * K * fluxEnvelopeMass b
  refine ⟨c/4,by positivity,charge C c D,charge_pos hC.le hc D,?_⟩
  intro a he u h t ht ht'
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := h.profile t ht
  have hd := (h.space t ht).differentiable (by simp)
  have hp := h.pos t ht.le
  have hw : FluxWeight (u t) K b :=
    MomentGrowth.weight_of_upper hd.continuous (fun v => (hp v).le) hA hα (hg he u h t ht.le ht')
  exact fun v p _ hs => dual_lower hd hp (hb t ht le_rfl) hw hC.le hc (ha he u h t ht.le) v p hs

/-- Bounds used only to justify the integrals. -/
structure Growth (f : Velocity → ℝ) (M : ℝ) : Prop where
  log_diff : Differentiable ℝ (logDensity f)
  flux_diff : Differentiable ℝ (meanFlux f)
  log : ∀ v, ‖logDensity f v‖ ≤ M * bracket v ^ 2
  score : ∀ v, ‖logGradient f v‖ ≤ M * bracket v ^ 2
  flux : ∀ v, ‖meanFlux f v‖ ≤ M * bracket v ^ 2
  derivative : ∀ v, ‖fderiv ℝ (meanFlux f) v‖ ≤ M * bracket v ^ 2
  defect : ∀ v, ‖meanDefect f v‖ ≤ M * bracket v ^ 2
  score_cont : Continuous (logGradient f)

theorem log_bound {f : Velocity → ℝ} {l L : ℝ} (hl : 0 < l) (hL : 0 < L)
    (h : GaussianProfile l L f) (hf : Continuous f) (v : Velocity) :
    ‖logDensity f v‖ ≤ logProfileBound l L * bracket v^2 := by
  have h₁ : Continuous (fun x => |log (f x)|) := (hf.log (fun x => (h.pos x).ne')).abs
  have h₂ : Continuous (fun x => logProfileBound l L * bracket x^2) := by
    simp only [bracket_sq]
    fun_prop
  have hh := Measure.dense_of_ae (h.abs_log_le hl hL) v
  rw [(isClosed_le h₁ h₂).closure_eq] at hh
  rw [Real.norm_eq_abs]
  exact hh

theorem growth {a : InitialBounds} {u : ℝ → Velocity → ℝ} {T : ℝ}
    (h : LocalLandauInputs a u) (hT : 0 < T) :
    ∃ M > (0:ℝ), (∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖logDensity (u t) v‖ ≤ M * bracket v ^ 2) ∧
      ∀ t, 0 < t → t ≤ T → Growth (u t) M := by
  obtain ⟨l,hl,L,hL,G,H,hg,hb⟩ := h.profile T hT
  let K := L * exp (l / 3) / (l / 3)
  let α := 2 * (l / 3)
  let D := 90 * H * K * fluxEnvelopeMass α
  let A := (3*G+5*H) * K * fluxEnvelopeMass α
  let M := max (logProfileBound l L) (max G (max D (max A (meanDefectScale G H K α))))
  have h₁ : logProfileBound l L ≤ M := le_max_left _ _
  have hM := (logProfileBound_pos l hL).trans_le h₁
  have hlog (t : ℝ) (ht : 0 ≤ t) (hT' : t ≤ T) (v : Velocity) :
      ‖logDensity (u t) v‖ ≤ M * bracket v ^ 2 :=
    (log_bound hl hL (hg t ht hT') (h.continuous t ht) v).trans
      (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
  refine ⟨M,hM,hlog,?_⟩
  intro t ht ht'
  have hp := h.pos t ht.le
  have hd := (h.space t ht).differentiable (by simp)
  have hw : FluxWeight (u t) K α := (hg t ht.le ht').fluxWeight hl hL
  have hb' := hb t ht ht'
  refine ⟨hd.log (fun v => (hp v).ne'),hb'.weightedFlux_diff hw,hlog t ht.le ht',?_,?_,?_,?_,
    hb'.diff.continuous⟩
  · intro v
    have hG : G ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    exact (hb'.gradient v).trans (mul_le_mul hG
      (le_self_pow₀ (bracket_ge_one v) (by decide : (2:ℕ) ≠ 0)) (bracket_pos v).le hM.le)
  · intro v
    have hA : A ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    exact (hb'.weighted_norm hw v).trans (hA.trans
      (le_mul_of_one_le_right hM.le (one_le_pow₀ (bracket_ge_one v))))
  · intro v
    have hD : D ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h' : ‖fderiv ℝ (meanFlux (u t)) v‖ ≤ D * bracket v := by
      unfold D
      rw [mul_right_comm _ (fluxEnvelopeMass α)]
      exact hb'.weighted_derivative_norm hw v
    exact h'.trans (mul_le_mul hD (le_self_pow₀ (bracket_ge_one v)
      (by decide : (2:ℕ) ≠ 0)) (bracket_pos v).le hM.le)
  · intro v
    have hr : meanDefectScale G H K α ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    exact (hb'.meanDefect_bound hw v).trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))

end FengWangKac.ShortLog
