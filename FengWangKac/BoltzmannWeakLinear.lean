import FengWangKac.BoltzmannCutoffMaxwell

/-! # Uniqueness for bounded Hilbert space evolutions tested against fixed vectors -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ℝ → E} {D : E →L[ℝ] E} {B T : ℝ}

def WeakLinear (D : E →L[ℝ] E) (X : ℝ → E) : Prop :=
  ∀ y : E, ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun r => ⟪X r,y⟫_ℝ) ⟪D (X t),y⟫_ℝ (Ici 0) t

theorem WeakLinear.continuous (h : WeakLinear D X) (hb : ∀ t, 0 ≤ t → ‖X t‖ ≤ B) :
    ContinuousOn X (Ici 0) := by
  have hB := (norm_nonneg _).trans (hb 0 le_rfl)
  suffices hl : LipschitzOnWith (‖D‖ * B).toNNReal X (Ici 0) from hl.continuousOn
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro t ht s hs
  rw [Real.coe_toNNReal _ (by positivity)]
  let y := X t - X s
  by_cases hy : y = 0
  · rw [show X t - X s = 0 from hy,norm_zero]
    positivity
  have hh : ‖⟪X t,y⟫_ℝ - ⟪X s,y⟫_ℝ‖ ≤ ‖D‖ * B * ‖y‖ * ‖t-s‖ := by
    apply (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => ⟪X r,y⟫_ℝ) (f' := fun r => ⟪D (X r),y⟫_ℝ)
      (fun r hr => h y r hr) _ hs ht
    intro r hr
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb r hr) (norm_nonneg _)))
      (norm_nonneg _))
  rw [← inner_sub_left,show X t - X s = y from rfl,real_inner_self_eq_norm_sq,
    Real.norm_of_nonneg (sq_nonneg _),sq,mul_right_comm] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hy)

theorem WeakLinear.zero (h : WeakLinear D X) (hb : ∀ t, 0 ≤ t → ‖X t‖ ≤ B)
    (hz : X 0 = 0) (ht : 0 ≤ T) : X T = 0 := by
  have hc := h.continuous hb
  let g := fun t => ‖D‖ * ‖X t‖
  have hg : ∀ r, 0 ≤ r → IntervalIntegrable g volume 0 r := by
    intro r hr
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    exact continuousOn_const.mul (hc.norm.mono Icc_subset_Ici_self)
  suffices hu : ‖X T‖ ≤ 0 * exp (‖D‖*T) by simpa using hu
  refine integral_gronwall (y := fun t => ‖X t‖) ht (norm_nonneg _) (hg _ ht)
    (fun _ _ => norm_nonneg _) ?_ (ae_of_all _ fun _ => le_rfl)
  intro r hr
  rw [zero_add]
  change ‖X r‖ ≤ _
  have hp := hr.1
  by_cases hy : X r = 0
  · rw [hy,norm_zero]
    exact intervalIntegral.integral_nonneg hp fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd : ∀ t ∈ Ioo 0 r, HasDerivAt (fun s => ⟪X s,X r⟫_ℝ) ⟪D (X t),X r⟫_ℝ t :=
    fun t ht => (h _ t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  have hi : IntervalIntegrable (fun t => ⟪D (X t),X r⟫_ℝ) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp]
    exact (D.continuous.comp_continuousOn (hc.mono Icc_subset_Ici_self)).inner continuousOn_const
  have hu := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t => ⟪D (X t),X r⟫_ℝ) hp (ae_of_all _ fun t _ => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _))) ((hg r hp).mul_const ‖X r‖)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp
    ((hc.mono Icc_subset_Ici_self).inner continuousOn_const) hd hi,hz,inner_zero_left,sub_zero,
    real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq,
    intervalIntegral.integral_mul_const] at hu
  exact le_of_mul_le_mul_right hu (norm_pos_iff.mpr hy)

end FengWangKac.Boltzmann
