import FengWangKac.SharpGeometryObservation
import FengWangKac.EmpiricalLaw
import FengWangKac.RenyiGaussian

/-!
# A uniform negative moment of a weighted affine observation
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.Sharp.Geometry

variable {l L : ℝ} {f : Velocity → ℝ}

private def scale (l L : ℝ) := 2 * L / (l/2) * exp (l/2)

private theorem absorb (hl : 0 < l) (hL : 0 < L) (v : Velocity) :
    2 * bracket v * (L * exp (-l * ‖v‖ ^ 2)) ≤ scale l L * exp (-(l/2) * ‖v‖ ^ 2) := by
  have hc := half_pos hl
  have hv : bracket v ≤ exp (l/2 * bracket v ^ 2) / (l/2) := by
    refine (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ 0)).trans ?_
    rw [le_div_iff₀ hc]
    linarith only [add_one_le_exp (l/2 * bracket v ^ 2)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv zero_le_two)
    (by positivity : 0 ≤ L * exp (-l * ‖v‖ ^ 2))).trans_eq ?_
  unfold scale
  rw [bracket_sq]
  calc
    _ = 2 * L / (l/2) * (exp (l/2 * (1+‖v‖^2)) * exp (-l * ‖v‖^2)) := by ring
    _ = _ := by rw [mul_assoc (2*L/(l/2)) (exp (l/2)),← exp_add,← exp_add]; ring_nf

def singleCost (l L : ℝ) := max 1
  (scale l L * ((∫ v : Velocity, exp (-(l/2) * ‖v‖ ^ 2)) + slabMass (l/2)))

theorem singleCost_pos (l L : ℝ) : 0 < singleCost l L := lt_max_of_lt_left zero_lt_one

theorem single_estimate (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    {q : AffineMode} (hq : 1/2 ≤ ‖q‖) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    (∀ᵐ v ∂μ, 0 < observation q v) ∧
    Integrable (fun v => observation q v ^ (-(1:ℝ)/8)) μ ∧
    (∫ v, observation q v ^ (-(1:ℝ)/8) ∂μ) ≤ singleCost l L := by
  intro μ
  obtain ⟨u,s,hu,hs⟩ := single_majorant hq
  obtain ⟨ha,g,hg,hi,hm⟩ := slab_estimate (half_pos hl) hu s
  have hac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  refine ⟨hac.ae_le (ha.mono fun v h => (hs v h).1),?_⟩
  let Z v := observation q v ^ (-(1:ℝ)/8)
  let G := fun v : Velocity => scale l L * (exp (-(l/2) * ‖v‖ ^ 2) + g v)
  have hg₀ := gaussian_integrable_velocity (half_pos hl)
  have hG : Integrable G := (hg₀.add hg).const_mul _
  have hz : AEStronglyMeasurable (fun v => Z v * f v) volume := by
    have hc : Continuous (observation q) := continuous_weight.mul
      ((frame_continuous.inner (𝕜 := ℝ) continuous_const).pow 2)
    exact (hc.measurable.pow_const _).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable
  have hb : ∀ᵐ v, ‖Z v * f v‖ ≤ G v := by
    filter_upwards [ha,hf.upper] with v hv hf'
    have hp : 0 ≤ Z v := Real.rpow_nonneg (observation_nonneg q v) _
    rw [Real.norm_of_nonneg (mul_nonneg hp (hf.pos v).le)]
    refine (mul_le_mul (hs v hv).2 hf' (hf.pos v).le
      (hp.trans (hs v hv).2)).trans ?_
    have hx := slab_nonneg (⟪v,u⟫_ℝ + s)
    have hsc : 0 ≤ scale l L := by unfold scale; positivity
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (absorb hl hL v) (by positivity)).trans ?_
    unfold G
    rw [mul_assoc,mul_add,mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_left ((mul_comm _ _).trans_le (hm v)) _) hsc
  have hZ := hG.mono' hz hb
  constructor
  · change Integrable Z (hf.toPositiveDensity.law : Measure Velocity)
    rw [PositiveDensity.law,ProbabilityMeasure.coe_mk,
      integrable_withDensity_iff_integrable_smul₀' hf.integrable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hZ.congr ?_
    filter_upwards with v
    rw [ENNReal.toReal_ofReal (hf.pos v).le,smul_eq_mul,mul_comm]
  · change (∫ v, Z v ∂(hf.toPositiveDensity.law : Measure Velocity)) ≤ _
    rw [PositiveDensity.integral_law]
    refine (integral_mono_ae hZ hG (hb.mono fun v h => (le_norm_self _).trans h)).trans ?_
    unfold G
    rw [integral_const_mul,integral_add hg₀ hg,hi]
    exact le_max_right _ _

end FengWangKac.Sharp.Geometry
