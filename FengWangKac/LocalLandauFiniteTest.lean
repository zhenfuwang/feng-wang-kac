import FengWangKac.MomentGradient

/-!
# Compact tests for finite moments

Multiplying by the Japanese bracket raises the degree of the test by
one. The weighted directional estimates are preserved by this operation.
Squaring the initial cutoff ensures the second derivative vanishes at
every zero, including the boundary of the support.
-/

noncomputable section
open Real Set Filter
open scoped ContDiff InnerProductSpace

namespace FengWangKac.FiniteCeiling
open Higher Higher.Cutoff

private theorem two_le : (1+1 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (1+1 : ℕ∞)))

private theorem bracket_smooth : ContDiff ℝ ∞ bracket :=
  (contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).sqrt
    (fun v => by dsimp; positivity)

private theorem bracket_estimate (v p : Velocity) :
    |⟪gradient bracket v,p⟫_ℝ| ≤ ‖p‖ ∧ |directionalSecond bracket v p| ≤ ‖p‖^2 := by
  let q := fun x : Velocity => 1 + ‖x‖^2
  have hq : ContDiff ℝ (1+1) q := contDiff_const.add (contDiff_norm_sq ℝ)
  have he : (fun x => bracket x * bracket x) = q := funext fun x =>
    (sq (bracket x)).symm.trans (bracket_sq x)
  have hf : ⟪gradient q v,p⟫_ℝ = 2 * ⟪v,p⟫_ℝ := by
    rw [← velocity_deriv_zero (hq.differentiable (by simp) v)]
    have h := ((velocity_line_deriv v p 0).norm_sq.const_add 1).deriv
    simpa only [q,zero_smul,add_zero] using h
  have hs : directionalSecond q v p = 2 * ‖p‖ ^ 2 := by
    have he' : q = radialProfile (fun x => 1+x) 1 := by
      funext x
      simp only [q,radialProfile,one_mul]
    have hd : deriv (fun x : ℝ => 1+x) = fun _ => 1 :=
      funext fun x => ((hasDerivAt_id' x).const_add 1).deriv
    have h : ContDiff ℝ (1+1) (fun x : ℝ => 1+x) := contDiff_const.add contDiff_id
    rw [he',directionalSecond_radialProfile h,hd]
    simp
  have hd := bracket_smooth.differentiable (by simp) v
  rw [← he,velocity_gradient_mul hd hd,inner_add_left,real_inner_smul_left] at hf
  rw [← he,directionalSecond_mul (bracket_smooth.of_le two_le) (bracket_smooth.of_le two_le)] at hs
  have hv := bracket_pos v
  have hf' : |⟪gradient bracket v,p⟫_ℝ| ≤ ‖p‖ := by
    apply le_of_mul_le_mul_left _ hv
    rw [show bracket v * |⟪gradient bracket v,p⟫_ℝ| = |bracket v * ⟪gradient bracket v,p⟫_ℝ| by rw [abs_mul,abs_of_pos hv],
      show bracket v * ⟪gradient bracket v,p⟫_ℝ = ⟪v,p⟫_ℝ by linarith only [hf]]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_le_bracket _) (norm_nonneg _))
  have hs' : 0 ≤ directionalSecond bracket v p := by
    apply nonneg_of_mul_nonneg_right _ hv
    linarith only [hs,sq_le_sq.mpr (hf'.trans (le_abs_self _))]
  refine ⟨hf',?_⟩
  rw [abs_of_nonneg hs']
  refine (le_mul_of_one_le_left hs' (bracket_ge_one v)).trans ?_
  linarith only [hs,sq_nonneg ⟪gradient bracket v,p⟫_ℝ]

def test : ℕ → ℝ → Velocity → ℝ
  | 0, R, v => bernsteinCutoff R v * bernsteinCutoff R v
  | n+1, R, v => bracket v * test n R v

theorem test_eq (n : ℕ) (R : ℝ) (v : Velocity) :
    test n R v = bracket v ^ n * (bernsteinCutoff R v) ^ 2 := by
  induction n with
  | zero => simp [test,sq]
  | succ n ih => rw [test,ih,pow_succ' (bracket v) n,mul_assoc]

theorem test_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (test n R) := by
  induction n with
  | zero => exact (bernsteinCutoff_smooth R).mul (bernsteinCutoff_smooth R)
  | succ n ih => exact bracket_smooth.mul ih

theorem test_compact (n : ℕ) {R : ℝ} (hR : 0 < R) : HasCompactSupport (test n R) := by
  induction n with
  | zero => exact (bernsteinCutoff_compact hR).mul_right
  | succ n ih => exact ih.mul_left

theorem test_range (n : ℕ) (R : ℝ) (v : Velocity) :
    test n R v ∈ Icc 0 (bracket v ^ n) := by
  have hp := pow_nonneg (bracket_pos v).le n
  rw [test_eq]
  exact ⟨mul_nonneg hp (sq_nonneg _),mul_le_of_le_one_right hp
    (pow_le_one₀ (bernsteinCutoff_range _ _).1 (bernsteinCutoff_range _ _).2)⟩

private theorem base :
    ∃ M ≥ (1:ℝ), ∀ R ≥ (1:ℝ), ∀ v p : Velocity,
      bracket v * |⟪gradient (test 0 R) v,p⟫_ℝ| ≤ M * ‖p‖ ∧
      bracket v * |directionalSecond (test 0 R) v p| ≤ M * ‖p‖ ^ 2 := by
  obtain ⟨M,hm,hχ⟩ := Cutoff.radial
  have hM := zero_lt_one.trans_le hm
  refine ⟨4*M,by linarith,?_⟩
  intro R hr v p
  let χ := bernsteinCutoff R
  have he : weightedCutoff 0 χ = χ := by funext x; simp [weightedCutoff]
  have hd := (bernsteinCutoff_smooth R).differentiable (by simp) v
  have hs := (bernsteinCutoff_smooth R).of_le two_le
  have hv := bracket_pos v
  have h₀ := bracket_ge_one v
  have hrange : χ v ∈ Icc 0 1 := bernsteinCutoff_range R v
  rw [show test 0 R = fun x => χ x * χ x from rfl,velocity_gradient_mul hd hd,
    inner_add_left,real_inner_smul_left,directionalSecond_mul hs hs]
  change bracket v * |χ v * ⟪gradient χ v,p⟫_ℝ + χ v * ⟪gradient χ v,p⟫_ℝ| ≤ _ ∧
    bracket v * |χ v * directionalSecond χ v p + χ v * directionalSecond χ v p +
      2 * (⟪gradient χ v,p⟫_ℝ * ⟪gradient χ v,p⟫_ℝ)| ≤ _
  rcases hrange.1.eq_or_lt with hz|hp
  · have hmin : IsLocalMin χ v := Eventually.of_forall fun x =>
      hz.ge.trans (bernsteinCutoff_range R x).1
    have hg : gradient χ v = 0 := by rw [gradient,hmin.fderiv_eq_zero,map_zero]
    simp only [← hz,hg,inner_zero_left,zero_mul,add_zero,mul_zero,abs_zero]
    constructor <;> positivity
  have h : Bounds 0 M χ := hχ R hr
  have hf := h.gradient hm v hp p
  have hsq := h.square v hp p
  have hess := h.hessian v hp p
  simp only [first,second,he,mul_zero,pow_zero,one_mul,abs_mul,abs_of_pos hv,
    abs_of_nonneg (sq_nonneg (bracket v)),mul_pow] at hf hsq hess
  have hff : bracket v * |χ v * ⟪gradient χ v,p⟫_ℝ| ≤ M * ‖p‖ := by
    rw [abs_mul,abs_of_pos hp,mul_left_comm]
    exact (mul_le_of_le_one_left (by positivity) hrange.2).trans hf
  have hss : bracket v ^ 2 * |χ v * directionalSecond χ v p| ≤ M * ‖p‖^2 := by
    rw [abs_mul,abs_of_pos hp,mul_left_comm]
    exact (mul_le_of_le_one_left (by positivity) hrange.2).trans hess
  constructor
  · rw [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hff,mul_nonneg hM.le (norm_nonneg p)]
  · refine le_trans (mul_le_mul_of_nonneg_right (le_self_pow₀ h₀ (by decide : 2 ≠ (0:ℕ)))
      (abs_nonneg _)) ?_
    rw [← two_mul,← sq]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (by positivity : 0 ≤ 2 *
      ⟪gradient χ v,p⟫_ℝ ^ 2)]
    linarith only [hss,hsq,mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hM.le hrange.2) (sq_nonneg ‖p‖)]

theorem test_derivatives (n : ℕ) :
    ∃ M ≥ (1:ℝ), ∀ R ≥ (1:ℝ), ∀ v p : Velocity,
      bracket v * |⟪gradient (test n R) v,p⟫_ℝ| ≤ M * bracket v ^ n * ‖p‖ ∧
      bracket v * |directionalSecond (test n R) v p| ≤ M * bracket v ^ n * ‖p‖ ^ 2 := by
  induction n with
  | zero => simpa only [pow_zero,mul_one] using base
  | succ n ih =>
    obtain ⟨M,hM,h⟩ := ih
    have hm := zero_lt_one.trans_le hM
    refine ⟨4*M,by linarith,fun R hr v p => ?_⟩
    have hv := bracket_pos v
    have hh := bracket_ge_one v
    have hf := test_smooth n R
    have ht := test_range n R v
    obtain ⟨hb,hd⟩ := bracket_estimate v p
    obtain ⟨h₁,h₂⟩ := h R hr v p
    have h₃ : |⟪gradient (test n R) v,p⟫_ℝ| ≤ M * bracket v ^ n * ‖p‖ :=
      (le_mul_of_one_le_left (abs_nonneg _) hh).trans h₁
    rw [show test (n+1) R = fun x => bracket x * test n R x from rfl,
      velocity_gradient_mul (bracket_smooth.differentiable (by simp) v)
        (hf.differentiable (by simp) v),inner_add_left,real_inner_smul_left,real_inner_smul_left,
      directionalSecond_mul (bracket_smooth.of_le two_le) (hf.of_le two_le)]
    constructor
    · rw [pow_succ',mul_assoc (4*M) (bracket v * _),mul_assoc (bracket v),
        mul_left_comm (4*M)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hv.le
      rw [abs_mul,abs_of_pos hv,abs_mul,abs_of_nonneg ht.1]
      linarith only [h₁,show 0 ≤ M * bracket v ^ n * ‖p‖ by positivity,mul_le_mul ht.2 hb (abs_nonneg _) (by positivity),
        le_mul_of_one_le_left (by positivity : 0 ≤ bracket v^n * ‖p‖) hM]
    · rw [pow_succ',mul_assoc (4*M) (bracket v * _),mul_assoc (bracket v),
        mul_left_comm (4*M)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)) hv.le
      simp only [abs_mul,abs_of_pos hv,abs_of_nonneg ht.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [h₂,mul_le_mul ht.2 hd (abs_nonneg _) (by positivity),
        mul_le_mul hb h₃ (abs_nonneg _) (norm_nonneg _),
        le_mul_of_one_le_left (by positivity : 0 ≤ bracket v^n * ‖p‖^2) hM]

end FengWangKac.FiniteCeiling
