import FengWangKac.LandauMass

/-!
# Compactly supported tests of the classical Landau equation

Joint smoothness at positive times supplies local domination of the time
derivative on the compact support of the test. Integration by parts then
needs integrability of the physical flux alone. Its spatial derivative need
only be continuous on compact sets.
-/

noncomputable section

open MeasureTheory Real Metric Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac

variable {f : ℝ → Velocity → ℝ} {χ : Velocity → ℝ}

/-- A compactly supported multiplier controls the divergence integral by
the first moment of the flux norm, without an integral of its derivative
on all of velocity space. -/
theorem integral_compact_divergence_le {X : Velocity → Velocity} {L : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ) (hl : ∀ v, ‖gradient χ v‖ ≤ L)
    (hx : ContDiff ℝ 1 X) (hi : Integrable X)
    (hd : Integrable (fun v => χ v * velocityDivergence X v)) :
    ‖∫ v, χ v * velocityDivergence X v‖ ≤ L * ∫ v, ‖X v‖ := by
  let Y := fun v => χ v • X v
  have hY : ContDiff ℝ 1 Y := hχ.smul hx
  have hkY : HasCompactSupport Y := hk.smul_right
  obtain ⟨iY,hzero⟩ := integral_velocityDivergence (hY.differentiable le_rfl)
    (hY.continuous.integrable_of_hasCompactSupport hkY)
    ((hY.continuous_fderiv le_rfl).norm.integrable_of_hasCompactSupport (hkY.fderiv ℝ).norm)
  rw [← sub_zero (∫ v, χ v * velocityDivergence X v), ← hzero, ← integral_sub hd iY,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul L)
  filter_upwards with v
  unfold Y
  rw [velocityDivergence_smul (hχ.differentiable le_rfl v) (hx.differentiable le_rfl v),
    sub_add_cancel_left,norm_neg,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hl v) (norm_nonneg _))

private theorem continuousOn_mass_divergence
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (he : ∀ t, 0 < t → LandauFluxEquationAt f t) :
    ContinuousOn (fun z : ℝ × Velocity => velocityDivergence (landauMassFlux (f z.1)) z.2)
      (Ioi 0 ×ˢ univ) := by
  let g := Function.uncurry f
  have hd : ContinuousOn (fun z => fderiv ℝ g z ((1 : ℝ),(0 : Velocity)))
      (Ioi 0 ×ˢ univ) :=
    (hs.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) (by simp)).clm_apply
      continuousOn_const
  apply hd.congr
  rintro ⟨t,v⟩ ht
  have hline : HasDerivAt (fun r => (r,v)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t v)
  have hg : DifferentiableAt ℝ g (t,v) :=
    (hs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ht)).differentiableAt (by simp)
  have hder := hg.hasFDerivAt.comp_hasDerivAt t hline
  exact (he t ht.1 v).unique hder

set_option maxHeartbeats 500000 in
private theorem compact_derivative {D : ℝ → Velocity → ℝ}
    (hc : ∀ s, 0 < s → Continuous (f s))
    (hD : ContinuousOn (Function.uncurry D) (Ioi 0 ×ˢ univ))
    (he : ∀ s, 0 < s → ∀ v, HasDerivAt (fun r => f r v) (D s v) s)
    (hχ : Continuous χ) (hk : HasCompactSupport χ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun v => χ v * D t v) ∧
      HasDerivAt (fun s => ∫ v, χ v * f s v) (∫ v, χ v * D t v) t := by
  let J := Icc (t / 2) (t + t / 2)
  have hJ : J ⊆ Ioi 0 := fun _ hs' => (half_pos ht).trans_le hs'.1
  have hnear (s : ℝ) (h : s ∈ ball t (t / 2)) : s ∈ J := by
    rw [mem_ball, Real.dist_eq, abs_lt] at h
    exact ⟨by linarith,by linarith⟩
  have hcD : Continuous (D t) :=
    continuousOn_univ.mp (hD.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht,mem_univ _⟩))
  have hcompact : IsCompact (J ×ˢ tsupport χ) := isCompact_Icc.prod hk.isCompact
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn
    (hD.mono (fun _ h => ⟨hJ h.1,mem_univ _⟩))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun s v => χ v * f s v) (F' := fun s v => χ v * D s v)
    (x₀ := t) (half_pos ht) ?_
    ((hχ.mul (hc t ht)).integrable_of_hasCompactSupport hk.mul_right)
    (hχ.mul hcD).aestronglyMeasurable ?_
    ((hχ.integrable_of_hasCompactSupport hk).norm.mul_const M) ?_
  · filter_upwards [lt_mem_nhds ht] with s hs'
    exact (hχ.mul (hc s hs')).aestronglyMeasurable
  · filter_upwards with v
    intro s h
    by_cases hv : v ∈ tsupport χ
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM (s,v) ⟨hnear s h,hv⟩) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hv]
  · filter_upwards with v
    intro s h
    exact (he s (hJ (hnear s h)) v).const_mul _

/-- Test the equation against a fixed compactly supported spatial multiplier.
No behavior of the time derivative near zero or at infinity is assumed. -/
theorem compact_mass_hasDerivAt
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (he : ∀ t, 0 < t → LandauFluxEquationAt f t) (hχ : Continuous χ)
    (hk : HasCompactSupport χ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun v => χ v * velocityDivergence (landauMassFlux (f t)) v) ∧
      HasDerivAt (fun s => ∫ v, χ v * f s v)
        (∫ v, χ v * velocityDivergence (landauMassFlux (f t)) v) t := by
  have hc (s : ℝ) (h : 0 < s) : Continuous (f s) :=
    continuousOn_univ.mp (hs.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨h,mem_univ _⟩))
  exact compact_derivative (D := fun s => velocityDivergence (landauMassFlux (f s)))
    hc (continuousOn_mass_divergence hs he) he hχ hk ht

end FengWangKac
