import FengWangKac.MomentGradient

/-!
# Radial cutoffs with adjustable transition width

The profile drops from one to zero in an annulus of fractional width
at most 1/H. Its cost in the weighted gradient inequality is quadratic
in H and independent of the outer radius.
-/

noncomputable section
open Real Set Finset Filter
open scoped InnerProductSpace ContDiff Topology

namespace FengWangKac.FiniteCeiling
open Higher Higher.Cutoff

private theorem zeroth (χ : Velocity → ℝ) : weightedCutoff 0 χ = χ := by
  funext v
  simp [weightedCutoff]

private def window (H x : ℝ) := bernsteinProfile (2 + H * (x - 1))

def shell (R H : ℝ) := radialProfile (fun x => window H x ^ 2) (1 / R ^ 2)

private theorem window_smooth (H : ℝ) : ContDiff ℝ ∞ (window H) :=
  bernsteinProfile_smooth.comp (by fun_prop)

theorem shell_smooth (R H : ℝ) : ContDiff ℝ ∞ (shell R H) :=
  radialProfile_smooth ((window_smooth H).pow 2) _

theorem shell_range (R H : ℝ) (v : Velocity) : shell R H v ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem shell_zero {R H : ℝ} (hR : 0 < R) (hH : 0 < H) {v : Velocity} (hv : R ≤ ‖v‖) :
    shell R H v = 0 := by
  have he : 1 ≤ 1 / R ^ 2 * ‖v‖ ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ hR.le hv _
  rw [shell,radialProfile,window,bernsteinProfile,smoothTransition.zero_of_nonpos
    (by linarith only [mul_nonneg hH.le (sub_nonneg.mpr he)])]
  norm_num

theorem shell_one {R d : ℝ} (hR : 0 < R) (hd : 0 < d) {v : Velocity} (hv : ‖v‖ ≤ R - d*R) :
    shell R (1/d) v = 1 := by
  have he : 1 / R ^ 2 * ‖v‖ ^ 2 ≤ 1 - d := by
    rw [div_mul_eq_mul_div, one_mul,div_le_iff₀ (by positivity)]
    have hx := hv.trans (sub_le_self _ (mul_nonneg hd.le hR.le))
    rw [sq ‖v‖]
    exact (mul_le_mul hv hx (norm_nonneg _) ((norm_nonneg _).trans hv)).trans_eq (by ring)
  rw [shell,radialProfile,window,bernsteinProfile,smoothTransition.one_of_one_le ?_,one_pow]
  have h : 1/d * (1 / R ^ 2 * ‖v‖ ^ 2 - 1) ≤ -1 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hd]
    linarith only [he]
  linarith only [h]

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

private theorem bounded_profile : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, x ≤ 2 →
    |deriv bernsteinProfile x| ≤ M ∧ |deriv (fun y => bernsteinProfile y ^ 2) x| ≤ M ∧
      |deriv (deriv (fun y => bernsteinProfile y ^ 2)) x| ≤ M := by
  obtain ⟨M,hM,h⟩ := profile_bound
  refine ⟨M,hM,fun x hx => ?_⟩
  rcases le_or_gt 0 x with hx' | hx'
  · exact h x ⟨hx',hx⟩
  have he : bernsteinProfile =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds hx'] with y hy
    exact smoothTransition.one_of_one_le (by linarith [show y < 0 from hy])
  have he' : (fun y => bernsteinProfile y ^ 2) =ᶠ[𝓝 x] fun _ => (1:ℝ)^2 :=
    by filter_upwards [he] with y hy; exact congrArg (fun x => x^2) hy
  rw [he.deriv_eq,he'.deriv_eq,he'.deriv.deriv_eq]
  simp [zero_le_one.trans hM]

private theorem transformed {g : ℝ → ℝ} (hg : ContDiff ℝ (1+1) g) (H x : ℝ) :
    deriv (fun y => g (2 + H*(y-1))) x = deriv g (2 + H*(x-1)) * H ∧
    deriv (deriv (fun y => g (2 + H*(y-1)))) x =
      deriv (deriv g) (2 + H*(x-1)) * H ^ 2 := by
  have ha (y : ℝ) : HasDerivAt (fun s => 2 + H*(s-1)) H y := by
    simpa using (((hasDerivAt_id' y).sub_const 1).const_mul H).const_add 2
  have he (y) := ((hg.differentiable (by simp) _).hasDerivAt.comp y (ha y)).deriv
  refine ⟨he x,?_⟩
  rw [show deriv (fun y => g (2 + H*(y-1))) = fun y => deriv g (2+H*(y-1))*H from funext he]
  exact (((hg.deriv'.differentiable le_rfl _).hasDerivAt.comp x (ha x)).mul_const H).deriv.trans
    (by ring)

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

theorem shells : ∃ B : ℝ, 1 ≤ B ∧ ∀ R H : ℝ, 1 ≤ R → 1 ≤ H →
    Bounds 0 (B * H^2) (shell R H) := by
  obtain ⟨M,hm,h⟩ := bounded_profile
  have hM := zero_lt_one.trans_le hm
  have hη : ContDiff ℝ (1+1) bernsteinProfile :=
    bernsteinProfile_smooth.of_le (WithTop.coe_le_coe.mpr (le_top (a := (1+1 : ℕ∞))))
  have hq (v w : Velocity) : |⟪v,w⟫_ℝ| ≤ bracket v * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_le_bracket _) (norm_nonneg _))
  let B := (12 * M) ^ 2 + 42 * M
  refine ⟨B,by unfold B; nlinarith [sq_nonneg (12 * M)],?_⟩
  intro R H hr hh
  have hR := zero_lt_one.trans_le hr
  have hH := zero_lt_one.trans_le hh
  have h₁ := one_le_mul_of_one_le_of_one_le hm hh
  have h₂ := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (n := 2) hh)
  have hη' : ContDiff ℝ (1+1) (window H) :=
    (window_smooth H).of_le (WithTop.coe_le_coe.mpr (le_top (a := (1+1 : ℕ∞))))
  have bound {v : Velocity} (hv : 0 < shell R H v) :
      let x := 1 / R ^ 2 * ‖v‖ ^ 2
      1 / R ^ 2 * bracket v ^ 2 ≤ 3 ∧ |deriv (window H) x| ≤ M*H ∧
      |deriv (fun y => window H y ^ 2) x| ≤ M*H^2 ∧
      |deriv (deriv (fun y => window H y ^ 2)) x| ≤ M*H^2 := by
    let x := 1 / R ^ 2 * ‖v‖ ^ 2
    have hx : x ≤ 1 := by
      have hv' := lt_of_not_ge (fun he => hv.ne' (shell_zero hR hH he))
      unfold x
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hv'.le _
    obtain ⟨hd,he,hf⟩ := h (2 + H*(x-1)) (by
      linarith only [mul_nonpos_of_nonneg_of_nonpos hH.le (sub_nonpos.mpr hx)])
    change _ ∧ |deriv (fun y => bernsteinProfile (2+H*(y-1))) x| ≤ _ ∧
      |deriv (fun y => bernsteinProfile (2+H*(y-1)) ^ 2) x| ≤ _ ∧
      |deriv (deriv (fun y => bernsteinProfile (2+H*(y-1)) ^ 2)) x| ≤ _
    simp only [(transformed hη H x).1,(transformed (hη.pow 2) H x).1,
      (transformed (hη.pow 2) H x).2,abs_mul,abs_of_pos hH,abs_of_nonneg (sq_nonneg H)]
    refine ⟨?_,mul_le_mul_of_nonneg_right hd hH.le,
      mul_le_mul he (le_self_pow₀ hh (by decide)) hH.le hM.le,
      mul_le_mul_of_nonneg_right hf (sq_nonneg _)⟩
    have ha : 1 / R ^ 2 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hr)
    rw [bracket_sq,mul_add,mul_one]
    unfold x at hx
    linarith
  refine ⟨shell_range R H,?_,?_⟩
  · intro v hv w
    obtain ⟨ha,hd,_,_⟩ := bound hv
    have hsq := scalar_square (by positivity : 0 ≤ 1 / R ^ 2) (bracket_pos v) h₁ (norm_nonneg w)
      (hq v w) hd ha
    have heq := frameQuadratic_gradient_radialProfile_sq hη' (1 / R ^ 2) (fun _ => w) v
    have hgrad :
        ⟪gradient (shell R H) v,w⟫_ℝ ^ 2 =
          shell R H v * ((4 * (1 / R ^ 2) * deriv (window H)
            (1 / R ^ 2 * ‖v‖ ^ 2)) ^ 2 * ⟪v,w⟫_ℝ ^ 2) := by
      simp only [frameQuadratic,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_ofNat] at heq
      unfold shell
      linarith only [heq]
    simp only [first,zeroth,mul_zero,pow_zero,one_mul,mul_pow,hgrad]
    calc
      _ = shell R H v * (bracket v ^ 2 *
          (4 * (1 / R ^ 2) * deriv (window H) (1 / R ^ 2 * ‖v‖ ^ 2)) ^ 2 * ⟪v,w⟫_ℝ ^ 2) := by ring
      _ ≤ shell R H v * ((12 * (M*H)) ^ 2 * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hv.le
      _ = (12 * (M*H)) ^ 2 * shell R H v * ‖w‖ ^ 2 := by ring
      _ ≤ _ := by
        have : (12 * (M*H)) ^ 2 ≤ B*H^2 := by unfold B; nlinarith only [mul_nonneg hM.le (sq_nonneg H)]
        gcongr
  · intro v hv w
    obtain ⟨ha,_,hd,he⟩ := bound hv
    have hs := scalar_second (by positivity : 0 ≤ 1 / R ^ 2) (bracket_pos v) h₂ (norm_nonneg w)
      (hq v w) hd he ha
    simp only [second,zeroth,mul_zero,pow_zero,one_mul,shell,
      directionalSecond_radialProfile (hη'.pow 2)]
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold B
    nlinarith only [mul_nonneg (sq_nonneg (12*M)) (sq_nonneg H)]

end FengWangKac.FiniteCeiling
