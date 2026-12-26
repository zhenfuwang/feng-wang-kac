import FengWangKac.InitialComparison

/-!
# Comparing sums of affine residuals and their first derivatives

The upper observable is uniformly bounded. The barrier is chosen large
enough to restrict any crossing to a unit neighborhood of the center,
where the ellipticity constant is fixed.
-/

noncomputable section
open Set
open scoped ContDiff

namespace FengWangKac.OrderedInitial
open InitialComparison

theorem compare {c C J L D E H : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hJ : 0 ≤ J) (hL : 14*C+1 ≤ L) (hD : 0 ≤ D) (hE : 0 ≤ E) (hH : 0 ≤ H) :
    ∃ A > (0 : ℝ), ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ (y : Velocity)
      (σ : ℝ → Velocity → DiffusionFrame) (Z V : ℝ → Velocity → ℝ),
      ContinuousOn (Function.uncurry Z) (Ioi 0 ×ˢ univ) →
      ContinuousOn (Function.uncurry V) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → ContDiff ℝ (1+1) (Z t) ∧ ContDiff ℝ (1+1) (V t)) →
      (∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => Z s v) t ∧
        DifferentiableAt ℝ (fun s => V s v) t) →
      (∀ t ∈ Ioc 0 T, ∀ v, Z t v ∈ Icc 0 H) →
      (∀ t ∈ Ioc 0 T, ∀ v, ‖v-y‖ ≤ 1 → scoreOperator (σ t v) 0 Z t v ≤ D) →
      (∀ t ∈ Ioc 0 T, ∀ v, ‖v-y‖ ≤ 1 → scoreOperator (σ t v) 0 V t v ≤
        -c * Z t v + E * (‖v-y‖^2 + L*t)) →
      (∀ t ∈ Ioc 0 T, ∀ v, V t v ∈ Icc 0 (J * (‖v-y‖^2 + L*t)^2)) →
      (∀ t ∈ Ioc 0 T, ∀ v p, frameQuadratic (σ t v) p ≤ C * ‖p‖^2) →
      Z T y ≤ A*T := by
  let B := 1/c
  let K := D+B*E+(H+B*J+1)
  have hB : 0 < B := by unfold B; positivity
  have he : B*c = 1 := one_div_mul_cancel hc.ne'
  have hK : 0 < K := by unfold K; positivity
  have hk : D+B*E < K := lt_add_of_pos_right _ (by positivity)
  have hk' : H+B*J ≤ K := (le_add_of_nonneg_right zero_le_one).trans
    (le_add_of_nonneg_left (by positivity))
  have hL' : 1 ≤ L := by linarith
  have hl := zero_lt_one.trans_le hL'
  refine ⟨2*K*L^2,by positivity,?_⟩
  intro T hT hT' y σ Z V hz hv hspace htime hz' htop hlow hb hcoeff
  let s := T/2
  have hs : 0 < s := half_pos hT
  have hst : s ≤ T := half_le_self hT.le
  let Q := fun (t : ℝ) (v : Velocity) => (‖v-y‖^2 + L*t)^2
  let U := fun (t : ℝ) (v : Velocity) => (t-s)*Z t v + B*V t v
  let F := fun (t : ℝ) (v : Velocity) => K*Q t v
  have hq (t : ℝ) : ContDiff ℝ (1+1) (Q t) :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).pow 2
  have dq (t : ℝ) (v : Velocity) : DifferentiableAt ℝ (fun r => Q r v) t := by
    unfold Q
    fun_prop
  have ha (t) (ht : t ∈ Icc s T) (v : Velocity) (hx : 1 ≤ ‖v-y‖) : U t v ≤ F t v := by
    have ht' : t ∈ Ioc 0 T := ⟨hs.trans_le ht.1,ht.2⟩
    have hq' : 1 ≤ Q t v := one_le_pow₀ (le_add_of_le_of_nonneg (one_le_pow₀ hx)
      (mul_nonneg hl.le ht'.1.le))
    have h1 : (t-s)*Z t v ≤ H * Q t v := by
      have hle := (sub_le_self t hs.le).trans (ht.2.trans hT')
      exact ((mul_le_of_le_one_left (hz' t ht' v).1 hle).trans (hz' t ht' v).2).trans
        (le_mul_of_one_le_right hH hq')
    refine (add_le_add h1 (mul_le_mul_of_nonneg_left (hb t ht' v).2 hB.le)).trans ?_
    rw [← mul_assoc B,← add_mul]
    exact mul_le_mul_of_nonneg_right hk' (sq_nonneg _)
  have hfinal : U T y ≤ F T y := by
    refine compare_from_positive (u := U) (f := F) σ hs hst ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ y
    · exact (((continuous_fst.sub continuous_const).continuousOn.mul hz).add
        (continuousOn_const.mul hv))
    · apply Continuous.continuousOn
      unfold F Q Function.uncurry
      fun_prop
    · intro t ht
      obtain ⟨dz,dv⟩ := hspace t ht
      exact (contDiff_const.mul dz).add (contDiff_const.mul dv)
    · exact fun t _ => contDiff_const.mul (hq t)
    · intro t ht v
      obtain ⟨dz,dv⟩ := htime t ht v
      exact (((differentiableAt_fun_id (𝕜 := ℝ)).sub_const s).mul dz).add (dv.const_mul B)
    · exact fun t _ v => (dq t v).const_mul K
    · intro v
      simp only [U,sub_self,zero_mul,zero_add]
      refine (mul_le_mul_of_nonneg_left (hb s ⟨hs,hst⟩ v).2 hB.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hH).trans hk') (sq_nonneg _)
    · exact ⟨‖y‖+1,fun t ht v hv' => ha t ht v (by linarith only [hv',norm_sub_norm_le v y])⟩
    · intro t ht v hfail
      have ht' : t ∈ Ioc 0 T := ⟨hs.trans ht.1,ht.2⟩
      have hx : ‖v-y‖ ≤ 1 := le_of_not_gt fun hx =>
        hfail.not_ge (ha t ⟨ht.1.le,ht.2⟩ v hx.le)
      obtain ⟨zu,vu⟩ := hspace t ht'.1
      obtain ⟨dz,dv⟩ := htime t ht'.1 v
      have hr : t ≤ ‖v-y‖^2 + L*t :=
        (le_mul_of_one_le_left ht'.1.le hL').trans (le_add_of_nonneg_left (sq_nonneg _))
      have h₁ := (mul_le_mul_of_nonneg_left (htop t ht' v hx) (sub_nonneg.mpr ht.1.le)).trans
        (mul_le_mul_of_nonneg_right ((sub_le_self t hs.le).trans hr) hD)
      have h₂ := mul_le_mul_of_nonneg_left (hlow t ht' v hx) hB.le
      unfold U F
      rw [operator_sum (u := Z) (f := V) s B zu vu dz dv, operator_scale K (hq t) (dq t v)]
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
        (InitialBarrier.quartic y hC.le hL _ (hcoeff t ht' v) t ht'.1.le v) hK.le)
      linarith only [h₁,h₂,congrArg (fun a => a*Z t v) he,
        mul_lt_mul_of_pos_right hk (ht'.1.trans_le hr)]
  have hle := (le_add_of_nonneg_right (mul_nonneg hB.le (hb T ⟨hT,le_rfl⟩ y).1)).trans hfinal
  simp only [F,Q,s,sub_self,norm_zero,zero_pow (by decide : 2 ≠ (0 : ℕ)),zero_add] at hle
  apply le_of_mul_le_mul_left _ hT
  linarith only [hle]

end FengWangKac.OrderedInitial
