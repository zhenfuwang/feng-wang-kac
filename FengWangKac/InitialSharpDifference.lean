import FengWangKac.InitialBernsteinData

/-!
# A sharp initial bound on centered second differences

Integrating the first derivative of the centered difference along
the increment retains the exact Hessian coefficient. Continuity of
the scalar initial envelope then gives a common comparison radius
for all centers in a bounded ball.
-/

noncomputable section
open Set Metric Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.InitialSharp

variable {a : InitialBounds} {f : Velocity → ℝ} {C R ε : ℝ}

/-- Local operator norm control of the Hessian, with no loss in the
coefficient of the squared increment. -/
theorem second_difference_bound (hd : Differentiable ℝ f) (x h : Velocity)
    (hg : ∀ z ∈ closedBall x ‖h‖, DifferentiableAt ℝ (gradient f) z)
    (hb : ∀ z ∈ closedBall x ‖h‖, ‖fderiv ℝ (gradient f) z‖ ≤ C) :
    |f (x+h) + f (x-h) - 2*f x| ≤ C * ‖h‖^2 := by
  have hC := (norm_nonneg _).trans (hb x (mem_closedBall_self (norm_nonneg _)))
  let g := fun s : ℝ => f (x+s • h) + f (x-s • h) - 2*f x
  let d := fun s : ℝ => ⟪gradient f (x+s • h) - gradient f (x-s • h),h⟫_ℝ
  have hder (s : ℝ) : HasDerivAt g (d s) s := by
    have hp : HasDerivAt (fun r : ℝ => x+r • h) h s := by
      simpa using ((hasDerivAt_id' s).smul_const h).const_add x
    have hm : HasDerivAt (fun r : ℝ => x-r • h) (-h) s := by
      simpa using ((hasDerivAt_id' s).smul_const h).const_sub x
    have he := (((hd _).hasFDerivAt.comp_hasDerivAt s hp).add
      ((hd _).hasFDerivAt.comp_hasDerivAt s hm)).sub_const (2*f x)
    simpa only [g,d,inner_sub_left,gradient,toDual_symm_apply,map_neg,Pi.add_apply,← sub_eq_add_neg,
      Function.comp_def] using he
  have hdiff : Differentiable ℝ g := fun s => (hder s).differentiableAt
  let B := fun s : ℝ => C * ‖h‖ ^ 2 * s ^ 2
  have hB (s : ℝ) : HasDerivAt B (C * ‖h‖ ^ 2 * (2*s)) s := by
    simpa [B] using ((hasDerivAt_id' s).pow 2).const_mul (C * ‖h‖ ^ 2)
  have hbound (s : ℝ) (hs : s ∈ Ico 0 1) : ‖d s‖ ≤ C * ‖h‖ ^ 2 * (2*s) := by
    have hn : ‖s • h‖ ≤ ‖h‖ := by
      rw [norm_smul,Real.norm_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
    have hp : x+s • h ∈ closedBall x ‖h‖ := by
      rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    have hm : x-s • h ∈ closedBall x ‖h‖ := by
      rwa [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    have he := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_fderiv_le hg hb hm hp
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right he
      (norm_nonneg _)).trans ?_)
    rw [show x+s • h-(x-s • h) = s • h+s • h by abel]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) hC) (norm_nonneg _)).trans_eq ?_
    rw [norm_smul,Real.norm_of_nonneg hs.1]
    ring
  have hi : ‖g 0‖ ≤ B 0 := by simp [g,B,two_mul]
  have he := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (hdiff.continuous.continuousOn (s := Icc (0:ℝ) 1))
    (fun s _ => (hder s).hasDerivWithinAt) hi hB hbound (right_mem_Icc.mpr zero_le_one)
  simpa only [g,B,one_smul,one_pow,mul_one,Real.norm_eq_abs] using he

theorem initial_curvature (hi : InitialDensity a f) (v : Velocity) :
    ‖fderiv ℝ (gradient f) v‖ ≤ (a.L₂ + a.L₁^2) * bracket v^2 * f v := by
  have he : gradient f = f • logGradient f :=
    funext (gradient_eq_density_smul_logGradient hi.differentiable hi.pos)
  have hdf : ‖fderiv ℝ f v‖ ≤ ‖f v‖ * (a.L₁ * bracket v) := by
    have he' : ‖gradient f v‖ = ‖fderiv ℝ f v‖ := (toDual ℝ Velocity).symm.norm_map _
    rw [← he',gradient_eq_density_smul_logGradient hi.differentiable hi.pos,norm_smul]
    exact mul_le_mul_of_nonneg_left (hi.gradient_bound v) (norm_nonneg _)
  rw [he,fderiv_smul (hi.differentiable v) (hi.gradient_diff v)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
  calc
    _ ≤ ‖f v‖ * (a.L₂ * bracket v^2) + ‖f v‖ * (a.L₁ * bracket v) * (a.L₁ * bracket v) :=
      add_le_add (mul_le_mul_of_nonneg_left (hi.hessian_bound v) (norm_nonneg _))
        (mul_le_mul hdf (hi.gradient_bound v) (norm_nonneg _) ((norm_nonneg _).trans hdf))
    _ = _ := by rw [Real.norm_of_nonneg (hi.nonneg v)]; ring

theorem initial_difference (hi : InitialDensity a f) (_hR : 0 < R) (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ y : Velocity, ‖y‖ ≤ R → ∀ x h : Velocity, ‖x-y‖ ≤ ρ → ‖h‖ ≤ ρ →
      |f (x+h) + f (x-h) - 2*f x| ≤
        ((a.L₂+a.L₁^2) * bracket y ^ 2 * f y + ε) * ‖h‖^2 := by
  let B := fun y => (a.L₂+a.L₁^2) * bracket y ^ 2 * f y
  have hc : Continuous B := by
    have hb : Continuous bracket := by unfold bracket; fun_prop
    exact (continuous_const.mul (hb.pow 2)).mul hi.continuous
  have hu := (isCompact_closedBall (0 : Velocity) (R+1)).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ,hδ,hb⟩ := Metric.uniformContinuousOn_iff_le.mp hu ε hε
  let ρ := min 1 δ / 2
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ + ρ ≤ min 1 δ := by unfold ρ; exact le_of_eq (add_halves _)
  refine ⟨ρ,hr,?_⟩
  intro y hy x h hx hh
  refine second_difference_bound hi.differentiable x h
    (fun z _ => InitialBernstein.initial_gradient_diff hi z) ?_
  intro z hz
  rw [mem_closedBall] at hz
  have hd : dist z y ≤ min 1 δ := by
    rw [← dist_eq_norm] at hx
    exact (dist_triangle z x y).trans ((add_le_add (hz.trans hh) hx).trans hr')
  have hy' : y ∈ closedBall (0 : Velocity) (R+1) := by
    rw [mem_closedBall,dist_zero_right]
    exact hy.trans (le_add_of_nonneg_right zero_le_one)
  have hz' : z ∈ closedBall (0 : Velocity) (R+1) := by
    refine (dist_triangle z y 0).trans ?_
    rw [dist_zero_right,add_comm R]
    exact add_le_add (hd.trans (min_le_left _ _)) hy
  have he := hb z hz' y hy' (hd.trans (min_le_right _ _))
  rw [Real.dist_eq] at he
  exact (initial_curvature hi z).trans (by
    change B z ≤ B y + ε
    linarith only [(abs_le.mp he).2])

end FengWangKac.InitialSharp
