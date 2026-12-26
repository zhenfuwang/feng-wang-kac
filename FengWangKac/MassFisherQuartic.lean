import FengWangKac.MassFisherCylinder
import FengWangKac.InitialComparisonOperator

/-!
# Quartic comparison on a bounded cylinder

The residual is bounded by its affine barrier up to the lateral
boundary. The localized differential estimate is needed only inside
the cylinder. Starting the comparison at half the terminal time
avoids differentiating the initial datum in time.
-/

noncomputable section
open Set
open scoped ContDiff

namespace FengWangKac.MassFisher
open InitialComparison

private theorem absorb_initial_terms {B M c D E J q z w v R U V K : ℝ}
    (hB : 0 < B) (hb : B * (2*c) = |M| + 1)
    (hk : |D| + B * |E| * J < K)
    (hq : q ∈ Icc 0 1) (hR : 0 < R) (hr : q ≤ R)
    (hz : z ∈ Icc 0 w) (hv : |v| ≤ J * R)
    (hu : U ≤ M * w + D) (hl : V ≤ -(2*c) * w + E * |v|) :
    z + q * U + B * V < K * R := by
  have hm : q * M ≤ |M| := (mul_le_mul_of_nonneg_left (le_abs_self M) hq.1).trans
    (mul_le_of_le_one_left (abs_nonneg _) hq.2)
  have hd : q * D ≤ |D| * R := by
    rw [mul_comm q]
    exact mul_le_mul (le_abs_self _) hr hq.1 (abs_nonneg _)
  have he : E * |v| ≤ |E| * (J * R) := mul_le_mul (le_abs_self _) hv (abs_nonneg _) (abs_nonneg _)
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hk hR)
  linarith only [hz.2,mul_le_mul_of_nonneg_right hm (hz.1.trans hz.2),hd,
    mul_le_mul_of_nonneg_left hu hq.1,mul_le_mul_of_nonneg_left (hl.trans
      (add_le_add le_rfl he)) hB.le,congrArg (fun b => b*w) hb]

/-- The constant is independent of the terminal time, the center,
the diffusion frame and the evolution. -/
theorem quartic_comparison {c C J L : ℝ} (hc : 0 < c) (M D E : ℝ)
    (hJ : 0 ≤ J) (hC : 0 ≤ C) (hL : 14*C+1 ≤ L) :
    ∃ A > (0 : ℝ), ∀ {T : ℝ}, 0 < T → T ≤ 1 → ∀ (R : ℝ) (y : Velocity), ‖y‖ ≤ R → ∀
      (σ : ℝ → Velocity → DiffusionFrame) (Z V W : ℝ → Velocity → ℝ),
      ContinuousOn (Function.uncurry Z) (Ioi 0 ×ˢ univ) →
      ContinuousOn (Function.uncurry V) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → ContDiff ℝ (1+1) (Z t) ∧ ContDiff ℝ (1+1) (V t)) →
      (∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => Z s v) t ∧
        DifferentiableAt ℝ (fun s => V s v) t) →
      (∀ t ∈ Ioc 0 T, ∀ v, ‖v‖ = R → Z t v = 0) →
      (∀ t ∈ Ioc 0 T, ∀ v, Z t v ∈ Icc 0 (W t v)) →
      (∀ t ∈ Ioc 0 T, ∀ v, ‖v‖ ≤ R → 0 < Z t v →
        scoreOperator (σ t v) 0 Z t v ≤ M * W t v + D) →
      (∀ t ∈ Ioc 0 T, ∀ v, ‖v‖ ≤ R →
        scoreOperator (σ t v) 0 (fun s x => V s x * V s x) t v ≤
          -(2*c) * W t v + E * |V t v|) →
      (∀ t ∈ Icc 0 T, ∀ v, ‖v‖ ≤ R → |V t v| ≤ J * (‖v-y‖^2 + L*t)) →
      (∀ t ∈ Ioc 0 T, ∀ v p, frameQuadratic (σ t v) p ≤ C * ‖p‖^2) →
      Z T y ≤ A*T := by
  let B := (|M|+1)/(2*c)
  have hB : 0 < B := by unfold B; positivity
  have hb : B * (2*c) = |M| + 1 := div_mul_cancel₀ _ (by positivity)
  let K := |D| + B * |E| * J + (B * J^2 + 1)
  have hK : 0 < K := by unfold K; positivity
  have hk : |D| + B * |E| * J < K := lt_add_of_pos_right _ (by positivity)
  have hk' : B * J^2 ≤ K := by
    unfold K
    exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_left (by positivity))
  have hL' : 1 ≤ L := by linarith only [hL,hC]
  have hl := zero_lt_one.trans_le hL'
  refine ⟨2 * K * L^2,by positivity,?_⟩
  intro T hT hT' R y hy σ Z V W hz hv hspace htime hsupp hzw htop hlow hbound hcoeff
  let s := T / 2
  have hs : 0 < s := half_pos hT
  have hst : s ≤ T := half_le_self hT.le
  let Q := fun (t : ℝ) (v : Velocity) => (‖v-y‖^2 + L*t)^2
  let U := fun (t : ℝ) (v : Velocity) => (t-s)*Z t v + B * (V t v * V t v)
  let F := fun (t : ℝ) (v : Velocity) => K * Q t v
  have hq (t : ℝ) : ContDiff ℝ (1+1) (Q t) :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).pow 2
  have dq (t : ℝ) (v : Velocity) : DifferentiableAt ℝ (fun r => Q r v) t := by
    unfold Q
    fun_prop
  have hbase (t : ℝ) (ht : t ∈ Icc 0 T) (v : Velocity) (hvr : ‖v‖ ≤ R) :
      B * (V t v * V t v) ≤ F t v := by
    rw [← sq,← sq_abs]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hbound t ht v hvr) 2) hB.le).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk' (sq_nonneg _)
  have hfinal : U T y ≤ F T y := by
    refine comparison (s := s) (T := T) (u := U) (f := F) σ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ T ⟨hst,le_rfl⟩ y hy
    · exact (((continuous_fst.sub continuous_const).continuousOn.mul hz).add
        (continuousOn_const.mul (hv.mul hv))).mono (fun _ h => ⟨hs.trans_le h.1.1,h.2⟩)
    · apply Continuous.continuousOn
      unfold F Q Function.uncurry
      fun_prop
    · intro t ht
      obtain ⟨dz,dv⟩ := hspace t (hs.trans ht.1)
      exact (contDiff_const.mul dz).add (contDiff_const.mul (dv.mul dv))
    · exact fun t _ => contDiff_const.mul (hq t)
    · intro t ht v
      obtain ⟨dz,dv⟩ := htime t (hs.trans ht.1) v
      exact (((differentiableAt_fun_id (𝕜 := ℝ)).sub_const s).mul dz).add
        ((dv.mul dv).const_mul B)
    · exact fun t _ v => (dq t v).const_mul K
    · intro v hvr
      simpa only [U,sub_self,zero_mul,zero_add] using hbase s ⟨hs.le,hst⟩ v hvr
    · intro t ht v hv'
      have ht' : t ∈ Ioc 0 T := ⟨hs.trans_le ht.1,ht.2⟩
      simp only [U,hsupp t ht' v hv',mul_zero,zero_add]
      exact hbase t ⟨ht'.1.le,ht.2⟩ v hv'.le
    · intro t ht v hvr hfail
      have ht' : t ∈ Ioc 0 T := ⟨hs.trans ht.1,ht.2⟩
      have hpos : 0 < Z t v := by
        by_contra! h
        exact hfail.not_ge ((add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr ht.1.le) h)).trans (hbase t ⟨ht'.1.le,ht.2⟩ v hvr))
      obtain ⟨zu,vu⟩ := hspace t ht'.1
      obtain ⟨dz,dv⟩ := htime t ht'.1 v
      have hr : t ≤ ‖v-y‖^2 + L*t :=
        (le_mul_of_one_le_left ht'.1.le hL').trans (le_add_of_nonneg_left (sq_nonneg _))
      have hd := sub_le_self t hs.le
      unfold U F
      rw [operator_sum (u := Z) (f := fun r x => V r x * V r x) s B zu (vu.mul vu)
        dz (dv.mul dv), operator_scale K (hq t) (dq t v)]
      exact (absorb_initial_terms hB hb hk
        ⟨sub_nonneg.mpr ht.1.le,hd.trans (ht.2.trans hT')⟩ (ht'.1.trans_le hr) (hd.trans hr)
        (hzw t ht' v) (hbound t ⟨ht'.1.le,ht.2⟩ v hvr) (htop t ht' v hvr hpos)
        (hlow t ht' v hvr)).trans_le (mul_le_mul_of_nonneg_left
          (InitialBarrier.quartic y hC hL _ (hcoeff t ht' v) t ht'.1.le v) hK.le)
  have he := (le_add_of_nonneg_right (mul_nonneg hB.le (mul_self_nonneg (V T y)))).trans hfinal
  simp only [F,Q,s,sub_self,norm_zero,zero_pow (by decide : 2 ≠ (0 : ℕ)),zero_add] at he
  apply le_of_mul_le_mul_left _ hT
  linarith only [he]

end FengWangKac.MassFisher
