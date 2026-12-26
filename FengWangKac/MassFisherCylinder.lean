import FengWangKac.InitialDifferenceLine
import FengWangKac.InitialBarrierAffine

/-!
# Comparison on a bounded velocity cylinder

The time interval may start after time zero. The comparison needs
the differential inequality only at interior points of strict failure.
There is no restriction at large velocities.
-/

noncomputable section
open MeasureTheory Real Filter Set Metric
open scoped ContDiff Topology

namespace FengWangKac.MassFisher

private theorem laplacian_le {u f : Velocity → ℝ} {v : Velocity}
    (hu : ContDiff ℝ (1 + 1) u) (hf : ContDiff ℝ (1 + 1) f)
    (hm : ∀ᶠ w in 𝓝 v, u w - f w ≤ u v - f v) (σ : DiffusionFrame) :
    frameLaplacian σ u v ≤ frameLaplacian σ f v := by
  refine Finset.sum_le_sum fun k _ => ?_
  let γ (r : ℝ) := v + r • σ k
  have hc : ContDiff ℝ (1 + 1) γ := by unfold γ; fun_prop
  have hh := (hu.comp hc).sub (hf.comp hc)
  have hmax : IsLocalMax (fun r => (u ∘ γ) r - (f ∘ γ) r) 0 := by
    have hx : Tendsto γ (𝓝 0) (𝓝 v) := by simpa [γ] using hc.continuous.tendsto 0
    filter_upwards [hx.eventually hm] with r hr
    simpa [γ] using hr
  have h := InitialDifference.second_nonpos_at_max (hh.differentiable (by simp))
    (hh.deriv'.differentiable le_rfl 0) hmax
  rw [InitialDifference.second_sub (hu.comp hc) (hf.comp hc)] at h
  exact sub_nonpos.mp h

private theorem derivative_nonneg {g : ℝ → ℝ} {s t : ℝ} (ht : s < t)
    (hg : DifferentiableAt ℝ g t) (hm : ∀ r ∈ Icc s t, g r ≤ g t) :
    0 ≤ deriv g t := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hg.hasDerivAt).1
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with r hr hr'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r ⟨le_of_lt hr', le_of_lt hr⟩))
    (sub_nonpos.mpr (le_of_lt hr))

variable {s T R : ℝ} {u f : ℝ → Velocity → ℝ}

theorem comparison (σ : ℝ → Velocity → DiffusionFrame)
    (hc : ContinuousOn (Function.uncurry u) (Icc s T ×ˢ univ))
    (hc' : ContinuousOn (Function.uncurry f) (Icc s T ×ˢ univ))
    (hu : ∀ t ∈ Ioc s T, ContDiff ℝ (1+1) (u t))
    (hf : ∀ t ∈ Ioc s T, ContDiff ℝ (1+1) (f t))
    (du : ∀ t ∈ Ioc s T, ∀ v, DifferentiableAt ℝ (fun r => u r v) t)
    (df : ∀ t ∈ Ioc s T, ∀ v, DifferentiableAt ℝ (fun r => f r v) t)
    (hinit : ∀ v, ‖v‖ ≤ R → u s v ≤ f s v)
    (hside : ∀ t ∈ Icc s T, ∀ v, ‖v‖ = R → u t v ≤ f t v)
    (hpde : ∀ t ∈ Ioc s T, ∀ v, ‖v‖ ≤ R → f t v < u t v →
      scoreOperator (σ t v) 0 u t v < scoreOperator (σ t v) 0 f t v)
    (t : ℝ) (ht : t ∈ Icc s T) (v : Velocity) (hv : ‖v‖ ≤ R) :
    u t v ≤ f t v := by
  by_contra! he
  let B := closedBall (0 : Velocity) R
  have hB (x) : x ∈ B ↔ ‖x‖ ≤ R := by simp [B]
  have htv : (t,v) ∈ Icc s T ×ˢ B := ⟨ht,(hB _).mpr hv⟩
  obtain ⟨⟨b,x⟩,⟨hb,hx⟩,hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Velocity) R)).exists_isMaxOn ⟨_,htv⟩
      ((hc.sub hc').mono fun z hz => ⟨hz.1,mem_univ _⟩)
  have hp : f b x < u b x := sub_pos.mp ((sub_pos.mpr he).trans_le (hmax htv))
  have hx' := (hB x).mp hx
  have hbl : s < b := lt_of_le_of_ne hb.1 fun hz => hp.not_ge (hz ▸ hinit x hx')
  have hxl := lt_of_le_of_ne hx' fun hz => hp.not_ge (hside b hb x hz)
  have hb' : b ∈ Ioc s T := ⟨hbl,hb.2⟩
  have htime : 0 ≤ deriv (fun r => u r x - f r x) b := by
    refine derivative_nonneg hbl ((du b hb' x).sub (df b hb' x)) ?_
    intro r hr
    exact hmax (show (r,x) ∈ Icc s T ×ˢ B from ⟨⟨hr.1,hr.2.trans hb.2⟩,hx⟩)
  rw [deriv_fun_sub (du b hb' x) (df b hb' x)] at htime
  have hspace : frameLaplacian (σ b x) (u b) x ≤ frameLaplacian (σ b x) (f b) x := by
    refine laplacian_le (hu b hb') (hf b hb') ?_ _
    filter_upwards [continuous_norm.continuousAt (gt_mem_nhds hxl)] with y hy
    exact hmax (show (b,y) ∈ Icc s T ×ˢ B from ⟨hb,(hB y).mpr (le_of_lt hy)⟩)
  have hbad := hpde b hb' x hx' hp
  simp only [scoreOperator, frameBilinear, inner_zero_left, zero_mul, Finset.sum_const_zero,
    mul_zero, sub_zero] at hbad
  linarith only [htime,hbad,hspace]

open InitialBarrier

/-- An affine residual controlled in the cylinder by a linear bound
has a quadratic estimate near every center at least two units inside. -/
theorem affine {C L E J : ℝ} {V : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    (y : Velocity) (hy : ‖y‖ + 2 ≤ R) (hC : 0 ≤ C) (hJ : 1 ≤ J)
    (hL : 14*C+1 ≤ L) (he : E < J*(L-6*C))
    (hS : ∀ t ∈ Ioc 0 T, ∀ v p, frameQuadratic (σ t v) p ≤ C*‖p‖^2)
    (hcont : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ))
    (hspace : ∀ t, 0<t → ContDiff ℝ (1+1) (V t))
    (htime : ∀ t, 0<t → ∀ v, DifferentiableAt ℝ (fun s => V s v) t)
    (hV : ∀ t ∈ Ioc 0 T, ∀ v, ‖v‖ ≤ R → |scoreOperator (σ t v) 0 V t v| ≤ E)
    (hi : ∀ v, |V 0 v| ≤ J * ‖v-y‖^2)
    (hb : ∀ t ∈ Icc 0 T, ∀ v, ‖v‖ ≤ R → |V t v| ≤ J * (1+‖v-y‖)) :
    ∀ t ∈ Icc 0 T, ∀ v, ‖v‖ ≤ R → |V t v| ≤ J*(‖v-y‖^2+L*t) := by
  have hj : 0 < J := by linarith
  have hl : 0 ≤ L := by linarith
  have hr (t : ℝ) : ContDiff ℝ (1+1) (fun x : Velocity => ‖x-y‖^2+L*t) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
  have hd (t : ℝ) (x : Velocity) :
      HasDerivAt (fun s : ℝ => J*(‖x-y‖^2+L*s)) (J * (L * 1)) t :=
    (((hasDerivAt_id' t).const_mul L).const_add _).const_mul J
  have hw (k : ℝ) (hk : |k| = 1) :
      ∀ t ∈ Icc 0 T, ∀ v, ‖v‖ ≤ R → k * V t v ≤ J*(‖v-y‖^2+L*t) := by
    have hkv (z : ℝ) : k * z ≤ |z| := by simpa [abs_mul,hk] using le_abs_self (k*z)
    have hc : Continuous (fun z : ℝ × Velocity => J*(‖z.2-y‖^2+L*z.1)) := by fun_prop
    refine comparison (u := fun t v => k * V t v) (f := fun t v => J*(‖v-y‖^2+L*t)) σ
      (continuousOn_const.mul (hcont.mono fun _ hz => ⟨hz.1.1,hz.2⟩)) hc.continuousOn
      (fun t ht => contDiff_const.mul (hspace t ht.1)) (fun t _ => contDiff_const.mul (hr t))
      (fun t ht v => (htime t ht.1 v).const_mul k) (fun t _ v => (hd t v).differentiableAt)
      (fun v _ => by simpa using (hkv _).trans (hi v)) ?_ ?_
    · intro t ht v hv
      have hr' : 2 ≤ ‖v-y‖ := by linarith only [hv,hy,norm_sub_norm_le v y]
      refine (hkv _).trans ((hb t ht v hv.le).trans ?_)
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hr',mul_nonneg hl ht.1]) hj.le
    · intro t ht v hv _
      have h₁ := (hkv _).trans (hV t ht v hv)
      have hx : ∀ p, frameBilinear (σ t v) 0 p = 0 := by simp [frameBilinear]
      simp only [scoreOperator,hx,mul_zero,sub_zero] at h₁ ⊢
      rw [deriv_const_mul k (htime t ht.1 v),lap_scale (hspace t ht.1),
        (hd t v).deriv,lap_scale (hr t),lap_radius]
      linarith only [he,h₁,mul_le_mul_of_nonneg_left (trace_bound _ (hS t ht v)) hj.le]
  intro t ht x hx
  exact abs_le.mpr ⟨by simpa using neg_le_neg (hw (-1) (by norm_num) t ht x hx),
    by simpa using hw 1 (by norm_num) t ht x hx⟩

end FengWangKac.MassFisher
