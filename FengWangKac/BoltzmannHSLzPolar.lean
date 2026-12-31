import FengWangKac.BoltzmannHSLzArchimedes
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Exact polar density of the angular surface measure -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem cos_image :
    (fun s => 1 + cos s) '' Icc (0:ℝ) π = Icc 0 2 := by
  ext x
  constructor
  · rintro ⟨s,_,rfl⟩
    constructor <;> linarith [Real.neg_one_le_cos s,Real.cos_le_one s]
  intro h
  refine ⟨arccos (x-1),⟨arccos_nonneg _,arccos_le_pi _⟩,?_⟩
  change 1 + cos (arccos (x-1)) = x
  rw [cos_arccos (by linarith [h.1]) (by linarith [h.2])]
  ring

theorem polar_map (e : Direction) :
    surface.map (fun d => arccos (dot e d)) = angleSurface := by
  obtain ⟨R,hR⟩ := move_axis pole e
  rw [← (turn_preserving R).map_eq,Measure.map_map
    (show Measurable (fun d => arccos (dot e d)) from measurable_arccos.comp (measurable_dot e)) (turn R).measurable,angleSurface]
  congr 1
  funext d
  change arccos ⟪(e:Velocity),R d⟫_ℝ = _
  rw [← hR,R.inner_map_map]
  rfl

theorem angle_density :
    angleSurface = (volume.restrict (Icc (0:ℝ) π)).withDensity
      (fun s => ENNReal.ofReal (2*π*sin s)) := by
  have ht : Measurable (fun x : ℝ => arccos (x-1)) := by fun_prop
  have he : angleSurface = (surface.map height).map (fun x => arccos (x-1)) := by
    rw [angleSurface,Measure.map_map ht height_cont.measurable]
    congr 1
    funext e
    simp only [Function.comp_apply,height,add_sub_cancel_left,dot]
    rw [real_inner_comm]
  have hd : ∀ x ∈ Icc (0:ℝ) π,
      HasDerivWithinAt (fun s => 1 + cos s) (-sin x) (Icc 0 π) x :=
    fun x _ => ((Real.hasDerivAt_cos x).const_add 1).hasDerivWithinAt
  have hi : InjOn (fun s => 1 + cos s) (Icc (0:ℝ) π) :=
    fun _ hx _ hy h => Real.strictAntiOn_cos.injOn hx hy (add_left_cancel h)
  rw [he,height_map]
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg ht,lintegral_smul_measure,smul_eq_mul,← cos_image,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hd hi,
    ← lintegral_const_mul _ (by fun_prop),lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
  simp only [Pi.mul_apply,abs_neg,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2),
    add_sub_cancel_left,arccos_cos hx.1 hx.2,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*π)]
  rw [mul_assoc]


theorem folded_density (b : Angular) :
    (angleMeasure b).restrict (Ioc (0:ℝ) (π/2)) =
      (volume.restrict (Ioc (0:ℝ) (π/2))).withDensity
        (fun s => ENNReal.ofReal (2*π*sin s) * ENNReal.ofReal (b (cos s))) := by
  have hi : Ioc (0:ℝ) (π/2) ⊆ Icc (0:ℝ) π := fun x hx =>
    ⟨hx.1.le,hx.2.trans (half_le_self pi_pos.le)⟩
  rw [angleMeasure,angle_density,restrict_withDensity measurableSet_Ioc,
    restrict_withDensity measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left hi]
  exact (withDensity_mul _ (show Measurable (fun s => ENNReal.ofReal (2*π*sin s)) by fun_prop)
    (show Measurable (fun s => ENNReal.ofReal (b (cos s))) from
      (b.measurable.comp measurable_cos).ennreal_ofReal)).symm

theorem kernel_density (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (π/2)), 2*π*sin s*b (cos s) = β s := by
  have hm : Measurable (fun s => ENNReal.ofReal (2*π*sin s) * ENNReal.ofReal (b (cos s))) :=
    (show Measurable (fun s => ENNReal.ofReal (2*π*sin s)) by fun_prop).mul
      (b.measurable.comp measurable_cos).ennreal_ofReal
  have h := (withDensity_eq_iff_of_sigmaFinite hm.aemeasurable
    hb.measurable.ennreal_ofReal.aemeasurable).mp ((folded_density b).symm.trans hb.marginal)
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with s hs ht
  have hβ : 0 ≤ β s :=
    le_trans (mul_nonneg hb.lower_pos.le (Real.rpow_nonneg ht.1.le _)) (hb.lower s ht)
  have h₁ : 0 ≤ 2*π*sin s := mul_nonneg (by positivity)
    (sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans (half_le_self pi_pos.le)))
  change ENNReal.ofReal (2*π*sin s) * ENNReal.ofReal (b (cos s)) = ENNReal.ofReal (β s) at hs
  rw [← ENNReal.ofReal_mul h₁] at hs
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg h₁ (b.nonneg _)) hβ).mp hs

end Fisher.LocalCap
end FengWangKac.Boltzmann
