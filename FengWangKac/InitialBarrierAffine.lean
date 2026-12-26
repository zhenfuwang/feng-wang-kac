import FengWangKac.InitialBarrier

/-!
# Initial Taylor remainder comparison

The forcing is bounded in absolute value. Apply comparison with the
same quadratic barrier for both signs. Linear growth at infinity
keeps both comparisons on bounded velocity sets.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.InitialBarrier

variable {C L E J T : ℝ} {V : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem lap_scale {f : Velocity → ℝ} (hf : ContDiff ℝ (1+1) f)
    (k : ℝ) (S : DiffusionFrame) (x : Velocity) :
    frameLaplacian S (fun v => k * f v) x = k * frameLaplacian S f x := by
  have h₀ : ContDiff ℝ (1+1) (fun _ : Velocity => k) := contDiff_const
  have hg : gradient (fun _ : Velocity => k) x = 0 := by simp [gradient]
  have hl : frameLaplacian S (fun _ => k) x = 0 := by simp [frameLaplacian,directionalSecond]
  rw [frameLaplacian_mul h₀ hf,hg,hl]
  simp [frameBilinear]

theorem affine (y : Velocity) (hC : 0 ≤ C) (hJ : 1 ≤ J)
    (hL : 14*C+1 ≤ L) (he : E < J*(L-6*C))
    (hS : ∀ t ∈ Ioc 0 T, ∀ v p, frameQuadratic (σ t v) p ≤ C*‖p‖^2)
    (hcont : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ))
    (hspace : ∀ t, 0<t → ContDiff ℝ (1+1) (V t))
    (htime : ∀ t, 0<t → ∀ v, DifferentiableAt ℝ (fun s => V s v) t)
    (hV : ∀ t ∈ Ioc 0 T, ∀ v, |scoreOperator (σ t v) 0 V t v| ≤ E)
    (hi : ∀ v, |V 0 v| ≤ J * ‖v-y‖^2)
    (hb : ∀ t ∈ Icc 0 T, ∀ v, |V t v| ≤ J * (1+‖v-y‖)) :
    ∀ t ∈ Icc 0 T, ∀ v, |V t v| ≤ J*(‖v-y‖^2+L*t) := by
  have hj : 0 < J := by linarith
  have hl : 0 ≤ L := by linarith
  have hr (t : ℝ) : ContDiff ℝ (1+1) (fun x : Velocity => ‖x-y‖^2+L*t) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
  have hd (t : ℝ) (x : Velocity) :
      HasDerivAt (fun s : ℝ => J*(‖x-y‖^2+L*s)) (J * (L * 1)) t :=
    (((hasDerivAt_id' t).const_mul L).const_add _).const_mul J
  have hw (k : ℝ) (hk : |k| = 1) :
      ∀ t, 0 ≤ t → t ≤ T → ∀ v, k * V t v ≤ J*(‖v-y‖^2+L*t) := by
    have hkv (z : ℝ) : k * z ≤ |z| := by simpa [abs_mul,hk] using le_abs_self (k*z)
    have hc : Continuous (fun z : ℝ × Velocity => J*(‖z.2-y‖^2+L*z.1)) := by fun_prop
    refine parabolic_comparison_until (u := fun t v => k * V t v)
      (f := fun t v => J*(‖v-y‖^2+L*t)) σ
      ((continuousOn_const.mul hcont).sub hc.continuousOn)
      (fun t ht => contDiff_const.mul (hspace t ht)) (fun t _ => contDiff_const.mul (hr t))
      (fun t ht v => (htime t ht v).const_mul k) (fun t _ v => (hd t v).differentiableAt)
      (fun v => by simpa using (hkv _).trans (hi v)) ?_ ?_
    · intro S _ hs ε hε
      refine ⟨‖y‖+2,fun t ht v hv => (sub_nonpos.mpr ?_).trans hε.le⟩
      have hr' : 2 ≤ ‖v-y‖ := by linarith only [hv,norm_sub_norm_le v y]
      refine (hkv _).trans ((hb t ⟨ht.1,ht.2.trans hs⟩ v).trans ?_)
      exact mul_le_mul_of_nonneg_left
        (by nlinarith only [hr',mul_nonneg hl ht.1]) hj.le
    · intro t ht htT v _
      have h₁ := (hkv _).trans (hV t ⟨ht,htT⟩ v)
      simp only [scoreOperator,show ∀ p, frameBilinear (σ t v) 0 p = 0 by simp [frameBilinear],
        mul_zero,sub_zero] at h₁
      rw [deriv_const_mul k (htime t ht v),lap_scale (hspace t ht),
        (hd t v).deriv,lap_scale (hr t),lap_radius]
      linarith only [he,h₁,mul_le_mul_of_nonneg_left
        (trace_bound _ (hS t ⟨ht,htT⟩ v)) hj.le]
  intro t ht x
  exact abs_le.mpr ⟨by simpa using neg_le_neg (hw (-1) (by norm_num) t ht.1 ht.2 x),
    by simpa using hw 1 (by norm_num) t ht.1 ht.2 x⟩

end FengWangKac.InitialBarrier
