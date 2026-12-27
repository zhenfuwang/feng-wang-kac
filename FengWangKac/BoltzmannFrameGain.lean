import FengWangKac.BoltzmannKick

/-! # Change of variables to the outgoing partner at fixed angle -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

def gainFactor (γ s : ℝ) := cos (s/2) ^ (-3-γ)

def recoil (s : ℝ) (x : Spin) := tan (s/2) • spinTangent x

theorem spin_dilate (hc : 0 < c) (γ : ℝ) (V : Frame) :
    MeasurePreserving (fun x : Spin => (c*x.1,x.2*V)) (spinLaw γ)
      (ENNReal.ofReal (c^(-3-γ)) • spinLaw γ) := by
  have hm : Measurable (fun r : ℝ => c*r) := by fun_prop
  have hr : MeasurePreserving (fun r : ℝ => c*r) (radialLaw γ)
      (ENNReal.ofReal (c^(-3-γ)) • radialLaw γ) := by
    refine ⟨hm,Measure.ext_of_lintegral _ fun F hF => ?_⟩
    rw [lintegral_map hF hm,radialLaw_scale hc γ hF,lintegral_smul_measure,smul_eq_mul]
  unfold spinLaw
  rw [← Measure.prod_smul_left]
  exact hr.prod (measurePreserving_mul_right uniformFrame V)

theorem frame_circle (s : ℝ) :
    ∃ V : Frame, frameMap V (circle 0) = circle s ∧
      frameMap V (circle (π/2)) = circle (s+π/2) := by
  refine pair_frame (by simp) (by simp) ?_
  simpa only [zero_add,circle_orthogonal] using
    (circle_orthogonal 0).trans (circle_orthogonal s).symm

theorem gain_transform (hc : 0 < cos (s/2)) (γ : ℝ) :
    ∃ T : Spin → Spin, MeasurePreserving T (spinLaw γ)
        (ENNReal.ofReal (gainFactor γ s) • spinLaw γ) ∧
      (∀ x, (T x).1 = cos (s/2)*x.1) ∧
      (∀ x, recoil s (T x) = kick s x) ∧
      (∀ v x, partner v (T x) = partner v x - kick s x) := by
  obtain ⟨V,hV,hW⟩ := frame_circle (s/2)
  refine ⟨_,spin_dilate hc γ V,fun _ => rfl,?_,?_⟩
  · intro x
    simp only [recoil,spinTangent,kick_half,spoke,frame_mul,hW,smul_smul]
    rw [← mul_assoc,Real.tan_eq_sin_div_cos,div_mul_cancel₀ _ hc.ne']
  · intro v x
    rw [partner_half]
    simp only [partner,spoke,frame_mul,hV,smul_smul]

theorem transverse_flip (γ : ℝ) :
    ∃ T : Spin → Spin, MeasurePreserving T (spinLaw γ) (spinLaw γ) ∧
      (∀ x, spinTangent (T x) = -spinTangent x) ∧
      (∀ v x, partner v (T x) = partner v x) := by
  have h : ⟪circle 0,circle (π/2)⟫_ℝ = 0 := by simpa using circle_orthogonal 0
  obtain ⟨V,hV,hW⟩ := pair_frame (x := circle 0) (u := circle 0)
    (y := circle (π/2)) (v := -circle (π/2)) rfl (by simp) (by rw [inner_neg_right,h,neg_zero])
  have hm := (MeasurePreserving.id (radialLaw γ)).prod
    (measurePreserving_mul_right uniformFrame V)
  refine ⟨fun x => (x.1,x.2*V),hm,?_,?_⟩
  · intro x
    simp only [spinTangent,spoke,frame_mul,hW,map_neg,smul_neg]
  · intro v x
    simp only [partner,spoke,frame_mul,hV]

theorem gain_formula (hc : 0 < cos (s/2)) (γ : ℝ) (v : Velocity)
    {F : Velocity × Velocity → ℝ} (hF : Measurable F) :
    (∫ x, F (partner v x - kick s x,kick s x) ∂spinLaw γ) =
      gainFactor γ s * ∫ x, F (partner v x,recoil s x) ∂spinLaw γ := by
  obtain ⟨T,hT,_,h₁,h₂⟩ := gain_transform hc γ
  have hm : Measurable (fun x : Spin => F (partner v x,recoil s x)) :=
    hF.comp ((measurable_const.sub (spinLaw_preserving γ 0).measurable).prodMk
      (measurable_const.smul (spinLaw_preserving γ (π/2)).measurable))
  have h := integral_preserving hT hm.aestronglyMeasurable
  simp only [h₁,h₂,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (show 0 ≤ gainFactor γ s from Real.rpow_nonneg hc.le _)] at h
  exact h

end FengWangKac.Boltzmann
