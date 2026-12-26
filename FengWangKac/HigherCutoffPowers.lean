import FengWangKac.HigherCutoffBasic

/-!
# Induction on the power of the bracket

The identity between two consecutive weights avoids differentiation of
negative powers at the origin. The product rule introduces only a bounded
radial projection of the direction and its squared norm.
-/

noncomputable section
open Real Set InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Higher.Cutoff

private def sqBracket (v : Velocity) := 1 + ‖v‖ ^ 2

private theorem sqBracket_smooth : ContDiff ℝ (1 + 1) sqBracket :=
  contDiff_const.add (contDiff_norm_sq ℝ)

private theorem sqBracket_first (v w : Velocity) :
    ⟪gradient sqBracket v,w⟫_ℝ = 2 * ⟪v,w⟫_ℝ := by
  rw [← velocity_deriv_zero (sqBracket_smooth.differentiable (by simp) v)]
  have h := ((velocity_line_deriv v w 0).norm_sq.const_add 1).deriv
  simpa only [sqBracket,zero_smul,add_zero] using h

private theorem sqBracket_second (v w : Velocity) :
    directionalSecond sqBracket v w = 2 * ‖w‖ ^ 2 := by
  have he : sqBracket = radialProfile (fun x => 1 + x) 1 := by
    funext v
    simp only [sqBracket,radialProfile,one_mul]
  have hd : deriv (fun x : ℝ => 1 + x) = fun _ => 1 :=
    funext fun x => ((hasDerivAt_id' x).const_add 1).deriv
  have hs : ContDiff ℝ (1 + 1) (fun x : ℝ => 1 + x) := contDiff_const.add contDiff_id
  rw [he,directionalSecond_radialProfile hs,hd]
  simp

private theorem pow_step (b : ℝ) (j : ℕ) : b ^ (2 * (j + 1)) = b ^ (2 * j) * b ^ 2 := by
  rw [Nat.mul_add,Nat.mul_one,pow_add]

private theorem cutoff_step (j : ℕ) (χ : Velocity → ℝ) :
    weightedCutoff j χ = fun v => weightedCutoff (j+1) χ v * sqBracket v := by
  funext v
  have hb := bracket_pos v
  rw [weightedCutoff,weightedCutoff,pow_step,show sqBracket v = bracket v ^ 2 from
    (bracket_sq v).symm]
  field_simp

private theorem step_equations (j : ℕ) {χ : Velocity → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (v w : Velocity) :
    first (j+1) χ v w = first j χ v w - 2 * (⟪v,w⟫_ℝ / bracket v) * χ v ∧
    second (j+1) χ v w = second j χ v w - 2 * χ v * ‖w‖ ^ 2 -
      4 * (⟪v,w⟫_ℝ / bracket v) * first (j+1) χ v w := by
  have hh : ContDiff ℝ (1 + 1) (weightedCutoff (j+1) χ) :=
    (weightedCutoff_smooth _ hχ).of_le (WithTop.coe_le_coe.mpr (le_top (a := (1 + 1 : ℕ∞))))
  have he : sqBracket v = bracket v ^ 2 := (bracket_sq v).symm
  have hb := bracket_pos v
  constructor
  · unfold first
    rw [cutoff_step j χ,velocity_gradient_mul (hh.differentiable (by simp) v)
      (sqBracket_smooth.differentiable (by simp) v),inner_add_left,
      real_inner_smul_left,real_inner_smul_left,sqBracket_first,he,
      ← weightedCutoff_cancel (j+1) χ v,pow_step]
    field_simp
    ring
  · unfold first second
    rw [cutoff_step j χ,directionalSecond_mul hh sqBracket_smooth,sqBracket_first,
      sqBracket_second,he,← weightedCutoff_cancel (j+1) χ v,pow_step]
    field_simp
    ring

private theorem scalar_step {M a s q d d₀ z z₀ : ℝ}
    (hm : 1 ≤ M) (ha : a ∈ Icc (0 : ℝ) 1) (hq : |q| ≤ s)
    (hd : d₀ ^ 2 ≤ M * a * s ^ 2) (hz : |z₀| ≤ M * s ^ 2)
    (ed : d = d₀ - 2 * q * a) (ez : z = z₀ - 2 * a * s ^ 2 - 4 * q * d) :
    d ^ 2 ≤ (12 * M + 30) * a * s ^ 2 ∧ |z| ≤ (12 * M + 30) * s ^ 2 := by
  have hM := zero_lt_one.trans_le hm
  have hs := (abs_nonneg _).trans hq
  have ha₀ := ha.1
  have ha₁ := ha.2
  have hd₁ : |d| ≤ (M + 2) * s := by
    rw [ed]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha₀,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ M * s + 2 * s * 1 := by
        have := first_bound hm ha₁ hs hd
        gcongr
      _ = _ := by ring
  constructor
  · have hq₂ : q ^ 2 * a ^ 2 ≤ s ^ 2 * a := by
      rw [← sq_abs q]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hq _) (pow_le_of_le_one ha₀ ha₁
        (by decide : (2 : ℕ) ≠ 0)) (sq_nonneg _) (sq_nonneg _)
    calc
      _ ≤ 2 * d₀ ^ 2 + 8 * (q ^ 2 * a ^ 2) := by
        rw [ed]
        nlinarith only [sq_nonneg (d₀ + 2 * q * a)]
      _ ≤ 2 * (M * a * s ^ 2) + 8 * (s ^ 2 * a) := by gcongr
      _ = (2 * M + 8) * a * s ^ 2 := by ring
      _ ≤ _ := by gcongr <;> linarith
  · rw [ez]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_of_nonneg (show 0 ≤ 2 * a * s ^ 2 by positivity),abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc
      _ ≤ M * s ^ 2 + 2 * 1 * s ^ 2 + 4 * s * ((M + 2) * s) := by gcongr
      _ = (5 * M + 10) * s ^ 2 := by ring
      _ ≤ _ := by gcongr <;> linarith

/-- Multiplying by one more inverse squared bracket keeps the estimates
uniform in the location of the cutoff. -/
theorem Bounds.step {j : ℕ} {M : ℝ} {χ : Velocity → ℝ} (h : Bounds j M χ)
    (hm : 1 ≤ M) (hχ : ContDiff ℝ ∞ χ) : Bounds (j+1) (12 * M + 30) χ := by
  have hstep (v : Velocity) (hv : 0 < χ v) (w : Velocity) := by
    have hq : |⟪v,w⟫_ℝ / bracket v| ≤ ‖w‖ := by
      rw [abs_div,abs_of_pos (bracket_pos v),div_le_iff₀' (bracket_pos v)]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_le_bracket _) (norm_nonneg _))
    obtain ⟨e₁,e₂⟩ := step_equations j hχ v w
    exact scalar_step hm (h.range v) hq (h.square v hv w) (h.hessian v hv w) e₁ e₂
  exact ⟨h.range,fun v hv w => (hstep v hv w).1,fun v hv w => (hstep v hv w).2⟩

def scale (M : ℝ) : ℕ → ℝ
  | 0 => M
  | j+1 => 12 * scale M j + 30

theorem scale_ge_one {M : ℝ} (hm : 1 ≤ M) (j : ℕ) : 1 ≤ scale M j := by
  induction j with
  | zero => exact hm
  | succ j ih => rw [scale]; linarith

theorem Bounds.all {M : ℝ} {χ : Velocity → ℝ} (h : Bounds 0 M χ)
    (hm : 1 ≤ M) (hχ : ContDiff ℝ ∞ χ) (j : ℕ) : Bounds j (scale M j) χ := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.step (scale_ge_one hm j) hχ

end FengWangKac.Higher.Cutoff
