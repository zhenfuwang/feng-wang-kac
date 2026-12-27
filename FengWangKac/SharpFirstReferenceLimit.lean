import FengWangKac.SharpFirstMajorMoment

/-! # Removing the velocity cutoff from the reference flux -/

noncomputable section
open MeasureTheory Real Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.First

variable {l L G H B C D : ℝ} {u : ℝ → Velocity → ℝ}
  {g f : Velocity → ℝ} {J : Velocity → Velocity}

def refConstant (l L G H : ℝ) :=
  |(3*G+5*H) * (L * exp (l/3)/(l/3)) * fluxEnvelopeMass (2*(l/3))|

theorem refFlux_norm (d : Reference l L G H u) (h : ℝ) {t : ℝ} (ht : 0 ≤ t) (v : Velocity) :
    ‖refFlux h u t v‖ ≤ smooth h (u t) v * refConstant l L G H := by
  refine smooth_norm_le (d.diff t ht).continuous _ _ fun y _ => ?_
  rw [landauMassFlux,norm_smul,Real.norm_of_nonneg ((d.profile t ht).pos _).le]
  exact mul_le_mul_of_nonneg_left (((d.flux t ht).weighted_norm
    ((d.profile t ht).fluxWeight d.lower d.upper) _).trans (le_abs_self _))
      ((d.profile t ht).pos _).le

theorem reference_limit (hs : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ f)
    (hg : ∀ v, 0 ≤ g v) (hi : Integrable g) (he : (∫ v, g v) = 1)
    (hf : PositiveDensity f) (hJ : Continuous J) (hc : 0 ≤ C)
    (hj : ∀ v, ‖J v‖ ≤ f v * C)
    (hb : 0 ≤ B) (hB : ∀ m v, ‖gradient (cutoff m) v‖ ≤ B) (w : MajorMoment B g f D) :
    (∀ m, ‖referenceRate J (fun v => cutoff m v * theta g f v)‖ ≤
      ((2+B)*2+D)*C) ∧
    Tendsto (fun m => referenceRate J (fun v => cutoff m v * theta g f v)) atTop
      (𝓝 (referenceRate J (theta g f))) := by
  let Y (v : Velocity) := ((2+B) * (g v + f v) + major B g f v * (g v + f v)) * C
  let X (m : ℕ) (v : Velocity) := ⟪gradient (fun w => cutoff m w * theta g f w) v,J v⟫_ℝ
  have hw := theta_smooth hs ht hg hf.pos
  have hy := (hi.add'' hf.integrable).const_mul (2+B)
  have hY : Integrable Y := (hy.add'' w.int).mul_const C
  have hX (m : ℕ) : AEStronglyMeasurable (X m) volume :=
    ((Bernstein.smooth_gradient ((cutoff_smooth m).mul hw)).continuous.inner hJ).aestronglyMeasurable
  have hu (m : ℕ) : ∀ᵐ v ∂volume, ‖X m v‖ ≤ Y v := by
    filter_upwards with v
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hj v) (norm_nonneg _)).trans ?_)
    unfold Y
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (truncate_theta hs ht hg hf.pos hb hB m v) hc
  constructor
  · intro m
    rw [referenceRate,norm_neg]
    refine (norm_integral_le_of_norm_le hY (hu m)).trans ?_
    unfold Y
    rw [integral_mul_const,integral_add hy w.int,integral_const_mul,
      integral_add hi hf.integrable,he,hf.mass,one_add_one_eq_two]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl w.bound) hc
  · have hx : Tendsto (fun m => ∫ v, X m v) atTop
        (𝓝 (∫ v, ⟪gradient (theta g f) v,J v⟫_ℝ)) := by
      refine tendsto_integral_of_dominated_convergence Y hX hY hu ?_
      filter_upwards with v
      apply tendsto_const_nhds.congr'
      filter_upwards [truncate_limit hw v] with m hm
      simp only [X,hm]
    exact hx.neg

end FengWangKac.Sharp.First
