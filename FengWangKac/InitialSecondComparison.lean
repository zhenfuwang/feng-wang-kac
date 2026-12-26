import FengWangKac.InitialComparisonOperator
import FengWangKac.InitialBarrier

/-!
# Time-weighted comparison for a second derivative

The top term vanishes at the starting time T/2. A quadratic barrier
absorbs the lower-order residual at the start and outside the support
of the top term. At a possible crossing the full Hessian is absorbed
by dissipation from the residual.
-/

noncomputable section
open Set
open scoped ContDiff

namespace FengWangKac.InitialSecond
open InitialComparison

private theorem absorb {U M c D q z w a b B K : ℝ}
    (hm : 0 ≤ M) (hb : 0 < B) (he : B*c = U+M) (hk : M+B*D < K)
    (hq : q ∈ Icc 0 1) (hw : 0 ≤ w) (hz : z ≤ U*w)
    (ha : a ≤ M*(w+1)) (hb' : b ≤ -c*w + D) :
    z + q*a + B*b < K := by
  have hq' := (mul_le_mul_of_nonneg_left ha hq.1).trans
    (mul_le_of_le_one_left (by positivity) hq.2)
  linarith only [hq',hz,mul_le_mul_of_nonneg_left hb' hb.le,hk,congrArg (fun x => x*w) he]

private theorem radius_subsolution {C L : ℝ} (hL : 6*C+1 ≤ L)
    (S : DiffusionFrame) (hS : ∀ p, frameQuadratic S p ≤ C * ‖p‖^2)
    (t : ℝ) (v y : Velocity) :
    1 ≤ scoreOperator S 0 (fun s x => ‖x-y‖^2 + L*s) t v := by
  have hd := ((hasDerivAt_id' t).const_mul L).const_add (‖v-y‖^2)
  rw [scoreOperator, InitialBarrier.lap_radius, hd.deriv,
    show frameBilinear S 0 _ = 0 by simp [frameBilinear]]
  linarith only [hL,InitialBarrier.trace_bound S hS]

theorem comparison {U M C c D J : ℝ}
    (hu : 0 < U) (hm : 0 < M) (hC : 0 < C) (hc : 0 < c)
    (hd : 0 ≤ D) (hj : 0 ≤ J) :
    ∃ A > (0 : ℝ), ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ (y : Velocity)
      (σ : ℝ → Velocity → DiffusionFrame) (Z V W : ℝ → Velocity → ℝ),
      ContinuousOn (Function.uncurry Z) (Ioi 0 ×ˢ univ) →
      ContinuousOn (Function.uncurry V) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → ContDiff ℝ (1+1) (Z t) ∧ ContDiff ℝ (1+1) (V t)) →
      (∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => Z s v) t ∧
        DifferentiableAt ℝ (fun s => V s v) t) →
      (∃ R, ∀ t ∈ Ioc 0 T, ∀ v, R < ‖v‖ → Z t v = 0) →
      (∀ t ∈ Ioc 0 T, ∀ v, 0 < Z t v → 0 ≤ W t v ∧ Z t v ≤ U * W t v ∧
        scoreOperator (σ t v) 0 Z t v ≤ M * (W t v + 1) ∧
        scoreOperator (σ t v) 0 V t v ≤ -c * W t v + D) →
      (∀ t ∈ Ioc 0 T, ∀ v, V t v ∈ Icc 0 (J * (‖v-y‖^2 + t))) →
      (∀ t ∈ Ioc 0 T, ∀ v p, frameQuadratic (σ t v) p ≤ C * ‖p‖^2) →
      Z T y ≤ A := by
  let B := (U+M)/c
  have hB : 0 < B := by unfold B; positivity
  have hb : B * c = U+M := div_mul_cancel₀ _ hc.ne'
  let K := M+B*D+(B*J+1)
  have hK : 0 < K := by unfold K; positivity
  have hk : M+B*D < K := lt_add_of_pos_right _ (by positivity)
  have hk' : B*J ≤ K :=
    (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_left (by positivity))
  let L := 6*C+1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hl := zero_lt_one.trans_le hL
  refine ⟨2*K*L,by positivity,?_⟩
  intro T hT hT' y σ Z V W hz hv hspace htime hsupp hpde hbound hcoeff
  let s := T / 2
  have hs : 0 < s := half_pos hT
  have hst : s ≤ T := half_le_self hT.le
  let Q := fun (t : ℝ) (v : Velocity) => ‖v-y‖^2 + L*t
  let H := fun (t : ℝ) (v : Velocity) => (t-s)*Z t v + B * V t v
  let F := fun (t : ℝ) (v : Velocity) => K * Q t v
  have hq (t : ℝ) : ContDiff ℝ (1+1) (Q t) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
  have dq (t : ℝ) (v : Velocity) : DifferentiableAt ℝ (fun r => Q r v) t := by
    unfold Q
    fun_prop
  have hbase (t : ℝ) (ht : t ∈ Ioc 0 T) (v : Velocity) : B * V t v ≤ F t v := by
    refine (mul_le_mul_of_nonneg_left (hbound t ht v).2 hB.le).trans ?_
    rw [← mul_assoc]
    have ht' := ht.1
    exact mul_le_mul hk' (add_le_add le_rfl (le_mul_of_one_le_left ht'.le hL))
      (by positivity) hK.le
  have hfinal : H T y ≤ F T y := by
    refine compare_from_positive (u := H) (f := F) σ hs hst ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ y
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
      exact (((differentiableAt_fun_id (𝕜 := ℝ)).sub_const s).mul dz).add
        (dv.const_mul B)
    · exact fun t _ v => (dq t v).const_mul K
    · intro v
      simpa only [H,sub_self,zero_mul,zero_add] using hbase s ⟨hs,hst⟩ v
    · obtain ⟨R,hR⟩ := hsupp
      refine ⟨R,fun t ht v hv' => ?_⟩
      have ht' : t ∈ Ioc 0 T := ⟨hs.trans_le ht.1,ht.2⟩
      simp only [H,hR t ht' v hv',mul_zero,zero_add]
      exact hbase t ht' v
    · intro t ht v hfail
      have ht' : t ∈ Ioc 0 T := ⟨hs.trans ht.1,ht.2⟩
      have hpos : 0 < Z t v := by
        by_contra! h
        exact hfail.not_ge ((add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr ht.1.le) h)).trans (hbase t ht' v))
      obtain ⟨zu,vu⟩ := hspace t ht'.1
      obtain ⟨dz,dv⟩ := htime t ht'.1 v
      obtain ⟨hw,hw',hz',hv'⟩ := hpde t ht' v hpos
      unfold H F
      rw [operator_sum (u := Z) (f := V) s B zu vu dz dv, operator_scale K (hq t) (dq t v)]
      refine (absorb hm.le hB hb hk ⟨sub_nonneg.mpr ht.1.le,
        (sub_le_self t hs.le).trans (ht.2.trans hT')⟩ hw hw' hz' hv').trans_le ?_
      exact le_mul_of_one_le_right hK.le
        (radius_subsolution (L := L) le_rfl _ (hcoeff t ht' v) t v y)
  have he := (le_add_of_nonneg_right
    (mul_nonneg hB.le (hbound T ⟨hT,le_rfl⟩ y).1)).trans hfinal
  simp only [F,Q,s,sub_self,norm_zero,zero_pow (by decide : 2 ≠ (0 : ℕ)),zero_add] at he
  apply le_of_mul_le_mul_left _ hT
  linarith only [he]

end FengWangKac.InitialSecond
