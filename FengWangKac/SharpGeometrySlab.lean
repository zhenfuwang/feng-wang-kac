import FengWangKac.FluxEnvelope
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Uniform Gaussian integral near an affine hyperplane

Rotate a unit normal into the first coordinate, then use the integrable
one-dimensional singularity on an interval of length two.
-/

noncomputable section
open MeasureTheory Real Metric Set
open scoped InnerProductSpace

namespace FengWangKac.Sharp.Geometry

def slab (t : ℝ) := (Iio (1 : ℝ)).indicator (fun r => r ^ (-(1 : ℝ)/4)) |t|

theorem slab_nonneg (t : ℝ) : 0 ≤ slab t := by
  unfold slab
  by_cases h : |t| < 1
  · rw [indicator_of_mem (show |t| ∈ Iio 1 from h)]
    exact Real.rpow_nonneg (abs_nonneg _) _
  · simp [h]

theorem slab_integrable : Integrable slab := by
  let g := (Iio (1:ℝ)).indicator (fun r => r ^ (-(1:ℝ)/4))
  change Integrable (fun x : ℝ => g ‖x‖)
  rw [integrable_fun_norm_addHaar]
  have hi : IntegrableOn (fun r : ℝ => r ^ (-(1:ℝ)/4)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  refine (hi.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  have h : 0 < r := hr
  simp [g,indicator,h]

private theorem split {u : Velocity} (hu : ‖u‖ = 1) :
    ∃ e : Velocity ≃ᵐ ℝ × (Fin 2 → ℝ), MeasurePreserving e ∧
      (∀ v, (e v).1 = ⟪v,u⟫_ℝ) ∧
      ∀ v, ‖(WithLp.toLp 2 (e v).2 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let b : Velocity := EuclideanSpace.single 0 1
  let R := (Submodule.span ℝ {u-b})ᗮ.reflection
  have he : R u = b := Submodule.reflection_sub (by simp [hu,b])
  have hp : MeasurePreserving R.toMeasurableEquiv := R.measurePreserving
  have hm := (hp.trans (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3))).trans
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin 3))
  refine ⟨_,hm,?_,?_⟩
  · intro v
    change (R v) 0 = _
    rw [← R.inner_map_map v u,he]
    simp [b,EuclideanSpace.inner_single_right]
  · intro v
    change ‖(WithLp.toLp 2 (fun j : Fin 2 => (R v) j.succ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ _
    conv_rhs => rw [← R.norm_map v]
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)

private def transverse (c : ℝ) (x : Fin 2 → ℝ) :=
  exp (-c * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2))‖ ^ 2)

def slabMass (c : ℝ) : ℝ := (∫ t, slab t) * ∫ x, transverse c x

theorem slab_estimate {c : ℝ} (hc : 0 < c) {u : Velocity} (hu : ‖u‖ = 1) (s : ℝ) :
    (∀ᵐ v : Velocity, ⟪v,u⟫_ℝ + s ≠ 0) ∧
    ∃ g : Velocity → ℝ, Integrable g ∧ (∫ v, g v) = slabMass c ∧
      ∀ v, slab (⟪v,u⟫_ℝ + s) * exp (-c * ‖v‖ ^ 2) ≤ g v := by
  obtain ⟨e,he,he₁,he₂⟩ := split hu
  constructor
  · have h₀ : ∀ᵐ t : ℝ, t ≠ -s := by simp [ae_iff]
    have h₁ : ∀ᵐ z : ℝ × (Fin 2 → ℝ), z.1 ≠ -s :=
      Measure.quasiMeasurePreserving_fst.ae h₀
    filter_upwards [he.quasiMeasurePreserving.ae h₁] with v hv
    rw [← he₁]
    exact fun h => hv (eq_neg_of_add_eq_zero_left h)
  · have ht : Integrable (transverse c) := by
      have hi : Integrable (fun x : EuclideanSpace ℝ (Fin 2) => exp (-c * ‖x‖ ^ 2)) :=
        Integrable.of_integral_ne_zero
          ((GaussianFourier.integral_rexp_neg_mul_sq_norm hc).trans_ne (by positivity))
      exact (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_of_integrable hi
    let g := fun z : ℝ × (Fin 2 → ℝ) => slab (z.1 + s) * transverse c z.2
    have hg : Integrable g := (slab_integrable.comp_add_right s).mul_prod ht
    refine ⟨g ∘ e,he.integrable_comp_of_integrable hg,?_,?_⟩
    · refine (he.integral_comp' g).trans ?_
      change (∫ z, slab (z.1 + s) * transverse c z.2 ∂volume.prod volume) = _
      rw [integral_prod_mul (fun t => slab (t+s)) (transverse c),integral_add_right_eq_self]
      rfl
    · intro v
      simp only [Function.comp_apply,g,he₁]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (he₂ v) (neg_nonpos.mpr hc.le))) (slab_nonneg _)

end FengWangKac.Sharp.Geometry
