import FengWangKac.SharpCrossKernel
import FengWangKac.SharpBalanceResponse
import FengWangKac.LandauDerivativeAnisotropic

/-! # The mean response equals the Landau quadratic form minus the mixed interaction -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}
open Balance

theorem flux_split (φ : Velocity → Velocity) (v w : Velocity) :
    ⟪φ w,flux φ (v,w)⟫_ℝ =
      ⟪φ w,coulomb (w-v) (φ w)⟫_ℝ - ⟪φ v,coulomb (v-w) (φ w)⟫_ℝ := by
  obtain ⟨T,ht⟩ := coulomb_linearMap_apply (w-v)
  simp only [flux,← ht,map_sub,inner_sub_right]
  rw [ht (φ v),coulomb_symmetric (w-v) (φ w) (φ v),
    real_inner_comm (φ v),MomentGrowth.coulomb_swap w v]

theorem response_column (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (s : Velocity → ℝ) (w : Velocity) (hi : Integrable (fun v => mixed f s φ (v,w))) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    ⟪φ w,response μ φ w⟫_ℝ * s w + (∫ v, mixed f s φ (v,w)) =
      landauQuadratic f w (φ w) * s w := by
  intro μ
  have hu := (row_square h.lower h.upper h.profile t.cont.measurable (t.budget h).1 w).1
  have hm : Measurable (fun x : Velocity => (x,w)) := measurable_id.prodMk measurable_const
  have hj : Integrable (fun v => flux φ (v,w)) μ :=
    hu.mono ((flux_measurable t.cont.measurable).comp hm).aestronglyMeasurable
      (ae_of_all _ fun _ => norm_le_raised _ _)
  have he : (∫ v, ⟪φ w,flux φ (v,w)⟫_ℝ ∂μ) = ⟪φ w,response μ φ w⟫_ℝ :=
    (innerSL ℝ (φ w)).integral_comp_comm hj
  have hk := ((h.profile.fluxWeight h.lower h.upper).landau_integrable w (φ w)).mul_const (s w)
  rw [← he,h.profile.toPositiveDensity.integral_law,landauQuadratic,← integral_mul_const,
    ← integral_mul_const,← eq_sub_iff_add_eq,← integral_sub hk hi]
  apply integral_congr_ae
  filter_upwards with v
  rw [flux_split]
  simp only [mixed]
  ring

theorem response_identity (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hs : ContDiff ℝ 1 g) (hb : Integrable (fun v => bracket v^8 * g v))
    (hi : Integrable (mixed f (g+f) (First.phi g f))) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let φ := First.phi g f
    Integrable (fun w => landauQuadratic f w (φ w) * (g+f) w) ∧
    localForm μ (g+f) φ + (∫ z, mixed f (g+f) φ z) =
      ∫ w, landauQuadratic f w (φ w) * (g+f) w := by
  intro μ φ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  have hj : Integrable (fun w => ⟪φ w,response μ φ w⟫_ℝ * (g+f) w) :=
    (shifted_pair h t hs hb (response_measurable (μ := μ) t.cont.measurable)
      (response_second h t) (firstIndex h.positive)).2.1
  have hk : Integrable (mixed f (g+f) φ) (volume.prod volume) := hi
  have he : (fun w => ⟪φ w,response μ φ w⟫_ℝ * (g+f) w +
      ∫ v, mixed f (g+f) φ (v,w)) =ᵐ[volume]
      (fun w => landauQuadratic f w (φ w) * (g+f) w) := by
    filter_upwards [hk.prod_left_ae] with w hw
    exact response_column h t (g+f) w hw
  refine ⟨(hj.add'' hk.integral_prod_right).congr he,?_⟩
  rw [← integral_congr_ae he,integral_add hj hk.integral_prod_right]
  exact congrArg (fun b => localForm μ (g+f) φ + b) (integral_prod_symm _ hk)

end FengWangKac.Sharp.Cross
