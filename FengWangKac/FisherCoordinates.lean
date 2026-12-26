import FengWangKac.RotationEnergy
import FengWangKac.RotationPairGradient
import FengWangKac.LandauEntropyPair

/-!
# Center and relative velocity in the Fisher calculation

The linear map from (c,r) to (c+r,c-r) squares to twice the identity
on a space of dimension six. Its absolute Jacobian is therefore eight.
In these variables the angular loss equals twice the pair dissipation.
The identities also hold on the diagonal, where both quantities vanish.
-/

noncomputable section

open MeasureTheory Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Rotation

def centeredCoordinates : Velocity × Velocity →ₗ[ℝ] Velocity × Velocity where
  toFun z := (z.1 + z.2, z.1 - z.2)
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> module
  map_smul' a x := by
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module

theorem centeredCoordinates_apply (c r : Velocity) :
    centeredCoordinates (c,r) = (c+r,c-r) := rfl

theorem centeredCoordinates_inverse (v w : Velocity) :
    centeredCoordinates ((1/2:ℝ) • (v+w),(1/2:ℝ) • (v-w)) = (v,w) := by
  rw [centeredCoordinates_apply]
  apply Prod.ext <;> dsimp <;> module

theorem centeredCoordinates_det : |LinearMap.det centeredCoordinates| = 8 := by
  have h : centeredCoordinates.comp centeredCoordinates = (2:ℝ) • LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [LinearMap.comp_apply,centeredCoordinates_apply,centeredCoordinates_apply,
      LinearMap.smul_apply,LinearMap.id_apply]
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd] <;> module
  have he := congrArg LinearMap.det h
  rw [LinearMap.det_comp,LinearMap.det_smul,LinearMap.det_id] at he
  apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 8)).mp
  rw [sq_abs, sq, he]
  norm_num [Velocity]

theorem centeredCoordinates_volume :
    Measure.map centeredCoordinates (volume.prod volume) =
      ENNReal.ofReal (1/8) • (volume.prod volume) := by
  have hd : LinearMap.det centeredCoordinates ≠ 0 :=
    abs_pos.mp (by rw [centeredCoordinates_det]; norm_num)
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd,abs_inv,centeredCoordinates_det,one_div]

private theorem centered_map_integrable {E : Type*} [NormedAddCommGroup E]
    {g : Velocity × Velocity → E} (hg : Integrable g) :
    Integrable g (Measure.map centeredCoordinates (volume.prod volume)) := by
  rw [centeredCoordinates_volume]
  exact hg.smul_measure ENNReal.ofReal_ne_top

theorem centered_integrable {E : Type*} [NormedAddCommGroup E]
    {g : Velocity × Velocity → E} (hg : Integrable g) :
    Integrable (fun z : Velocity × Velocity => g (z.1+z.2,z.1-z.2)) (volume.prod volume) := by
  have hm := centered_map_integrable hg
  exact (integrable_map_measure hm.aestronglyMeasurable
    centeredCoordinates.continuous_of_finiteDimensional.aemeasurable).mp hm

theorem centered_integral_prod {g : Velocity × Velocity → ℝ} (hg : Integrable g) :
    (∫ z : Velocity × Velocity, g (z.1+z.2,z.1-z.2) ∂volume.prod volume) =
      (∫ z, g z)/8 := by
  have hm := centered_map_integrable hg
  have he := integral_map centeredCoordinates.continuous_of_finiteDimensional.aemeasurable
    hm.aestronglyMeasurable
  refine he.symm.trans ?_
  rw [centeredCoordinates_volume,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal
    (by norm_num : (0:ℝ) ≤ 1/8)]
  change 1/8 * (∫ z, g z) = _
  ring

theorem centered_integral {g : Velocity × Velocity → ℝ} (hg : Integrable g) :
    (∫ c, ∫ r, g (c+r,c-r)) = (∫ z, g z)/8 := by
  rw [← centered_integral_prod hg,integral_prod _ (centered_integrable hg)]

def centeredLoss (f : Velocity → ℝ) (c r : Velocity) :=
  centeredProduct f c r * angularEnergy (logDensity (centeredProduct f c)) r / ‖r‖^3

variable {f : Velocity → ℝ}

theorem centeredLoss_eq (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v) (c r : Velocity) :
    centeredLoss f c r = 2 * landauDissipationDensity f (c+r,c-r) := by
  have hgrad : gradient (logDensity (centeredProduct f c)) r =
      logGradient f (c+r) - logGradient f (c-r) := logGradient_relative hf hp c r
  have hdiff := hf.differentiable (by simp)
  have he : c+r-(c-r) = (2:ℝ) • r := by module
  rw [centeredLoss,angularEnergy_eq,hgrad,← cross_norm_sq,centeredProduct]
  simp only [landauDissipationDensity,logGradient_maxwellian_ratio hdiff hp,coulomb_quadratic]
  rw [add_sub_add_comm (logGradient f (c+r)),he,map_add,cross_self_eq_zero,add_zero,
    map_smul,LinearMap.smul_apply,norm_smul,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem centeredLoss_integrable (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hi : Integrable (landauDissipationDensity f)) :
    Integrable (Function.uncurry (centeredLoss f)) (volume.prod volume) :=
  ((centered_integrable hi).const_mul 2).congr
    (ae_of_all _ fun z => (centeredLoss_eq hf hp z.1 z.2).symm)

theorem centeredLoss_integral (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hi : Integrable (landauDissipationDensity f)) :
    (∫ c, ∫ r, centeredLoss f c r) = landauEntropyDissipation f / 2 := by
  simp_rw [centeredLoss_eq hf hp,integral_const_mul]
  rw [centered_integral hi,landauEntropyDissipation]
  ring

end FengWangKac.Rotation
