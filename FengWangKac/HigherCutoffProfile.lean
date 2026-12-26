import FengWangKac.HigherCutoffBasic

/-!
# Bounds at degree zero for the squared cutoff

Both the constant profile and the same radial cutoff as in the gradient
argument satisfy the initial directional estimates. The constants are
uniform in the radius and the direction.
-/

noncomputable section
open Real Set Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.Higher.Cutoff

private theorem zeroth (χ : Velocity → ℝ) : weightedCutoff 0 χ = χ := by
  funext v
  simp [weightedCutoff]

theorem constant {M : ℝ} (hm : 1 ≤ M) : Bounds 0 M 1 := by
  have hM := zero_lt_one.trans_le hm
  have hzero : gradient (1 : Velocity → ℝ) = 0 := by
    funext v
    simp [gradient]
  refine ⟨fun _ => ⟨zero_le_one,le_rfl⟩,?_,?_⟩
  · intro v _ w
    simp only [first,zeroth,hzero,Pi.zero_apply,inner_zero_left,mul_zero,Pi.one_apply,zero_pow (by decide : 2 ≠ (0 : ℕ))]
    positivity
  · intro v _ w
    simp only [second,zeroth,directionalSecond,Pi.one_apply,deriv_const',mul_zero,abs_zero]
    positivity

private theorem profile_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 2,
    |deriv bernsteinProfile x| ≤ M ∧ |deriv (fun y => bernsteinProfile y ^ 2) x| ≤ M ∧
      |deriv (deriv (fun y => bernsteinProfile y ^ 2)) x| ≤ M := by
  have h : ContDiff ℝ (1+1) bernsteinProfile :=
    bernsteinProfile_smooth.of_le (WithTop.coe_le_coe.mpr (le_top (a := (1+1 : ℕ∞))))
  have h' : ContDiff ℝ (1+1) (fun y => bernsteinProfile y ^ 2) := h.pow 2
  let g := fun x => |deriv bernsteinProfile x| + |deriv (fun y => bernsteinProfile y ^ 2) x| +
    |deriv (deriv (fun y => bernsteinProfile y ^ 2)) x|
  have hc : Continuous g := (h.deriv'.continuous.abs.add h'.deriv'.continuous.abs).add
    (h'.deriv'.continuous_deriv le_rfl).abs
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 2) hc.continuousOn
  refine ⟨max 1 M,le_max_left _ _,fun x hx => ?_⟩
  have ht : g x ≤ max 1 M :=
    (le_abs_self _).trans ((hM x hx).trans (le_max_right _ _))
  unfold g at ht
  have h₁ := abs_nonneg (deriv bernsteinProfile x)
  have h₂ := abs_nonneg (deriv (fun y => bernsteinProfile y ^ 2) x)
  have h₃ := abs_nonneg (deriv (deriv (fun y => bernsteinProfile y ^ 2)) x)
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem scalar_square {a b q s d M : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hm : 1 ≤ M) (hs : 0 ≤ s) (hq : |q| ≤ b * s) (hd : |d| ≤ M) (hr : a * b ^ 2 ≤ 3) :
    b ^ 2 * (4 * a * d) ^ 2 * q ^ 2 ≤ (12 * M) ^ 2 * s ^ 2 := by
  have hM := zero_lt_one.trans_le hm
  calc
    _ = (b * (4 * a * |d|) * |q|) ^ 2 := by simp only [mul_pow,sq_abs]
    _ ≤ (b * (4 * a * M) * (b * s)) ^ 2 := by gcongr
    _ = (4 * M * (a * b ^ 2) * s) ^ 2 := by ring
    _ ≤ (4 * M * 3 * s) ^ 2 := by gcongr
    _ = _ := by ring

private theorem scalar_second {a b q s d e M : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hm : 1 ≤ M) (hs : 0 ≤ s) (hq : |q| ≤ b * s)
    (hd : |d| ≤ M) (he : |e| ≤ M) (hr : a * b ^ 2 ≤ 3) :
    |b ^ 2 * (e * (2 * a) ^ 2 * q ^ 2 + d * (2 * a) * s ^ 2)| ≤ 42 * M * s ^ 2 := by
  have hM := zero_lt_one.trans_le hm
  rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
  calc
    _ ≤ b ^ 2 * (|e * (2 * a) ^ 2 * q ^ 2| + |d * (2 * a) * s ^ 2|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
    _ ≤ b ^ 2 * (M * (2 * a) ^ 2 * (b*s) ^ 2 + M * (2 * a) * s ^ 2) := by
      simp only [abs_mul,abs_pow,abs_of_nonneg ha,abs_of_nonneg hs,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      gcongr
    _ = 4 * M * (a * b ^ 2) ^ 2 * s ^ 2 + 2 * M * (a * b ^ 2) * s ^ 2 := by ring
    _ ≤ 4 * M * 3 ^ 2 * s ^ 2 + 2 * M * 3 * s ^ 2 := by gcongr
    _ = _ := by ring

private theorem argument {R : ℝ} (hr : 1 ≤ R) {v : Velocity} (hv : 0 < bernsteinCutoff R v) :
    1 / R ^ 2 * ‖v‖ ^ 2 ∈ Icc (0 : ℝ) 2 ∧ 1 / R ^ 2 * bracket v ^ 2 ≤ 3 := by
  have h : 1 / R ^ 2 * ‖v‖ ^ 2 ≤ 2 := by
    by_contra! h'
    apply hv.ne'
    symm
    simp only [bernsteinCutoff,radialProfile,bernsteinProfile,smoothTransition.zero_of_nonpos
      (show 2 - 1 / R ^ 2 * ‖v‖ ^ 2 ≤ 0 by linarith)]
    norm_num
  have ha : 1 / R ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ hr
  refine ⟨⟨by positivity,h⟩,?_⟩
  rw [bracket_sq,mul_add,mul_one]
  linarith

theorem radial : ∃ B : ℝ, 1 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → Bounds 0 B (bernsteinCutoff R) := by
  obtain ⟨M,hm,h⟩ := profile_bound
  have hM := zero_lt_one.trans_le hm
  have hη : ContDiff ℝ (1+1) bernsteinProfile :=
    bernsteinProfile_smooth.of_le (WithTop.coe_le_coe.mpr (le_top (a := (1+1 : ℕ∞))))
  have hq (v w : Velocity) : |⟪v,w⟫_ℝ| ≤ bracket v * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_le_bracket _) (norm_nonneg _))
  let B := (12 * M) ^ 2 + 42 * M
  refine ⟨B,by unfold B; nlinarith [sq_nonneg (12 * M)],fun R hr =>
    ⟨bernsteinCutoff_range R,?_,?_⟩⟩
  · intro v hv w
    obtain ⟨hx,ha⟩ := argument hr hv
    obtain ⟨hd,_,_⟩ := h _ hx
    have hsq := scalar_square (by positivity : 0 ≤ 1 / R ^ 2) (bracket_pos v) hm (norm_nonneg w)
      (hq v w) hd ha
    have heq := frameQuadratic_gradient_radialProfile_sq hη (1 / R ^ 2) (fun _ => w) v
    have hgrad :
        ⟪gradient (bernsteinCutoff R) v,w⟫_ℝ ^ 2 =
          bernsteinCutoff R v * ((4 * (1 / R ^ 2) * deriv bernsteinProfile
            (1 / R ^ 2 * ‖v‖ ^ 2)) ^ 2 * ⟪v,w⟫_ℝ ^ 2) := by
      simp only [frameQuadratic,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_ofNat] at heq
      unfold bernsteinCutoff
      linarith only [heq]
    simp only [first,zeroth,mul_zero,pow_zero,one_mul,mul_pow,hgrad]
    calc
      _ = bernsteinCutoff R v * (bracket v ^ 2 *
          (4 * (1 / R ^ 2) * deriv bernsteinProfile (1 / R ^ 2 * ‖v‖ ^ 2)) ^ 2 * ⟪v,w⟫_ℝ ^ 2) := by ring
      _ ≤ bernsteinCutoff R v * ((12 * M) ^ 2 * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hv.le
      _ = (12 * M) ^ 2 * bernsteinCutoff R v * ‖w‖ ^ 2 := by ring
      _ ≤ _ := by
        have : (12 * M) ^ 2 ≤ B := le_add_of_nonneg_right (by positivity)
        gcongr
  · intro v hv w
    obtain ⟨hx,ha⟩ := argument hr hv
    obtain ⟨_,hd,he⟩ := h _ hx
    have hs := scalar_second (by positivity : 0 ≤ 1 / R ^ 2) (bracket_pos v) hm (norm_nonneg w)
      (hq v w) hd he ha
    simp only [second,zeroth,mul_zero,pow_zero,one_mul,bernsteinCutoff,
      directionalSecond_radialProfile (hη.pow 2)]
    exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))

end FengWangKac.Higher.Cutoff
