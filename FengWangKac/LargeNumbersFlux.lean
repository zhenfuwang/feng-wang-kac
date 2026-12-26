import FengWangKac.LargeNumbersFixed
import FengWangKac.LargeNumbers
import FengWangKac.FluxMean

/-!
# The centered truncated flux in Lemma 5.11

All estimates on the second velocity are independent of the first velocity
and of the truncation radius. One exponential moment of the reference law
is sufficient throughout.
-/

noncomputable section

open MeasureTheory Real Finset

namespace FengWangKac

/-- A probability density with a specified exponential energy moment. -/
structure ExponentialEnergy (f : Velocity → ℝ) (c M : ℝ) : Prop where
  nonneg : ∀ᵐ v ∂volume, 0 ≤ f v
  mass : (∫ v, f v) = 1
  rate_pos : 0 < c
  bound_pos : 0 < M
  integrable : Integrable (tiltedDensity c f)
  bound : (∫ v, tiltedDensity c f v) ≤ M

variable {f : Velocity → ℝ} {G H R c M : ℝ} {N : ℕ}

namespace ExponentialEnergy

theorem of_gaussian {L : ℝ} (hL : 0 < L)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1)
    (hg : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L)) :
    ExponentialEnergy f (2 * energyTilt L) (gaussianMomentBound L) := by
  have hi := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  obtain ⟨iz, hz⟩ := tiltedDensity_of_gaussian hL hi hf hg
  exact ⟨hf, h1, by unfold energyTilt; positivity,
    by unfold gaussianMomentBound energyTilt; positivity, iz, hz⟩

theorem density_integrable (e : ExponentialEnergy f c M) : Integrable f :=
  Integrable.of_integral_ne_zero (e.mass.trans_ne one_ne_zero)

theorem second_moment (e : ExponentialEnergy f c M) :
    Integrable (fun v => bracket v ^ 2 * f v) ∧ (∫ v, bracket v ^ 2 * f v) ≤ M / c := by
  have hi : Integrable (fun v => bracket v ^ 2 * f v) := by
    apply integrable_quadratic_observable (B := 1) e.rate_pos _ _
      (by rw [mul_one]) e.nonneg e.mass e.integrable
    · simp only [bracket_sq]
      fun_prop
    · intro v
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
  refine ⟨hi, (le_div_iff₀ e.rate_pos).mpr ?_⟩
  rw [← integral_mul_const]
  refine (integral_mono_ae (hi.mul_const c) e.integrable ?_).trans e.bound
  filter_upwards [e.nonneg] with v hv
  rw [tiltedDensity, mul_comm _ c, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (c * bracket v ^ 2)]) hv

end ExponentialEnergy

/-- The centered random vector for each of the other particles. -/
def centeredSmallFlux (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :=
  smallFlux f R v w - smallMeanFlux f R v

/-- A common bound for the self term and the coefficient of the energy. -/
def centeredFluxBound (G H c M : ℝ) := 1 + (3 * G + 5 * H) * (1 + M / c)

namespace FluxBounds

theorem centeredFluxBound_pos (h : FluxBounds f G H) (e : ExponentialEnergy f c M) :
    0 < centeredFluxBound G H c M := by
  have := h.gradient_nonneg
  have := h.hessian_nonneg
  have := e.rate_pos
  have := e.bound_pos
  unfold centeredFluxBound
  positivity

theorem measurable_smallFlux_pair (h : FluxBounds f G H) (R : ℝ) :
    Measurable (Function.uncurry (smallFlux f R)) := by
  have hz : Continuous (fun z : Velocity × Velocity => z.1 - z.2) :=
    continuous_fst.sub continuous_snd
  have hp : Continuous (fun z : Velocity × Velocity => logGradient f z.1 - logGradient f z.2) :=
    (h.diff.continuous.comp continuous_fst).sub (h.diff.continuous.comp continuous_snd)
  have hc := (fluxCutoff_smooth R).continuous.measurable
  exact ((hc.comp measurable_fst).mul (hc.comp measurable_snd)).smul
    (hz.norm.measurable.inv.smul (hp.measurable.sub
      (((hz.inner (𝕜 := ℝ) hp).measurable.div (hz.norm.measurable.pow_const 2)).smul hz.measurable)))

theorem measurable_smallMeanFlux (h : FluxBounds f G H) (hi : Integrable f) (R : ℝ) :
    Measurable (smallMeanFlux f R) := by
  let g := hi.aestronglyMeasurable.mk f
  have hg : Measurable g := hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : smallMeanFlux f R = fun v => ∫ w, g w • smallFlux f R v w := by
    funext v
    refine integral_congr_ae ?_
    filter_upwards [hi.aestronglyMeasurable.ae_eq_mk] with w hw
    rw [hw]
  rw [he]
  have hm : StronglyMeasurable (Function.uncurry (fun v w => g w • smallFlux f R v w)) :=
    ((hg.comp measurable_snd).smul (h.measurable_smallFlux_pair R)).stronglyMeasurable
  exact hm.integral_prod_right.measurable

private theorem measurable_pair_apply {Ω : Type} [MeasurableSpace Ω]
    (T : Velocity → Velocity → Velocity) (ht : Measurable (Function.uncurry T))
    {v w : Ω → Velocity} (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => T (v x) (w x)) :=
  ht.comp (hv.prodMk hw)

theorem measurable_smallFlux_right (h : FluxBounds f G H) (R : ℝ) (v : Velocity) :
    Measurable (smallFlux f R v) :=
  measurable_pair_apply (smallFlux f R) (h.measurable_smallFlux_pair R)
    (measurable_const (a := v)) measurable_id

theorem measurable_smallFluxTest (h : FluxBounds f G H) (hi : Integrable f) (R : ℝ)
    (i : Fin N) : Measurable (fun V : Configuration N => smallFluxTest f R V i) := by
  have hsum : Measurable (fun V : Configuration N => ∑ j, smallFlux f R (V i) (V j)) :=
    measurable_fun_sum _ fun j _ => measurable_pair_apply (smallFlux f R)
      (h.measurable_smallFlux_pair R) (measurable_pi_apply i) (measurable_pi_apply j)
  unfold smallFluxTest defectTest
  have hm : Measurable (fun V : Configuration N => smallMeanFlux f R (V i)) :=
    (h.measurable_smallMeanFlux hi R).comp (measurable_pi_apply i)
  exact ((measurable_const (a := (N : ℝ)⁻¹)).smul hsum).sub hm

theorem smallFlux_right (h : FluxBounds f G H) (R : ℝ) (v w : Velocity) :
    ‖smallFlux f R v w‖ ≤ (3 * G + 5 * H) * bracket w ^ 2 := by
  have hn := mul_nonneg (fluxCutoff_nonneg R v) (fluxCutoff_nonneg R w)
  rw [smallFlux, norm_smul, Real.norm_of_nonneg hn]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (fluxCutoff_le_one R v) (fluxCutoff_nonneg R w)
      (fluxCutoff_le_one R w))).trans (h.flux_right _ _)

theorem smallFlux_integral_bound (h : FluxBounds f G H) (e : ExponentialEnergy f c M)
    (R : ℝ) (v : Velocity) :
    Integrable (fun w => f w • smallFlux f R v w) ∧
      ‖smallMeanFlux f R v‖ ≤ (3 * G + 5 * H) * (M / c) := by
  have hC : 0 ≤ 3 * G + 5 * H := by linarith [h.gradient_nonneg, h.hessian_nonneg]
  have hi := e.second_moment.1.const_mul (3 * G + 5 * H)
  have hu : ∀ᵐ w ∂volume, ‖f w • smallFlux f R v w‖ ≤
      (3 * G + 5 * H) * (bracket w ^ 2 * f w) := by
    filter_upwards [e.nonneg] with w hw
    rw [norm_smul, Real.norm_of_nonneg hw, ← mul_assoc, mul_comm (f w)]
    exact mul_le_mul_of_nonneg_right (h.smallFlux_right _ _ _) hw
  have hm := h.measurable_smallFlux_right R v
  have im : AEStronglyMeasurable (fun w => f w • smallFlux f R v w) volume :=
    e.density_integrable.aestronglyMeasurable.smul hm.aestronglyMeasurable
  refine ⟨hi.mono' im hu, ?_⟩
  unfold smallMeanFlux
  refine (norm_integral_le_of_norm_le hi hu).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left e.second_moment.2 hC

theorem centeredSmallFlux_bounds (h : FluxBounds f G H) (e : ExponentialEnergy f c M)
    (R : ℝ) (v : Velocity) :
    ‖smallMeanFlux f R v‖ ≤ centeredFluxBound G H c M ∧
      ∀ w, ‖centeredSmallFlux f R v w‖ ≤ centeredFluxBound G H c M * bracket w ^ 2 := by
  have hj := (h.smallFlux_integral_bound e R v).2
  have hC : 0 ≤ 3 * G + 5 * H := by linarith [h.gradient_nonneg, h.hessian_nonneg]
  constructor
  · unfold centeredFluxBound
    linarith only [hj, hC]
  intro w
  refine (norm_sub_le _ _).trans ?_
  have hh : ‖smallMeanFlux f R v‖ ≤ ‖smallMeanFlux f R v‖ * bracket w ^ 2 :=
    le_mul_of_one_le_right (norm_nonneg _) (by rw [bracket_sq]; simp)
  unfold centeredFluxBound
  linarith only [h.smallFlux_right R v w, hh, mul_le_mul_of_nonneg_right hj
    (sq_nonneg (bracket w)), sq_nonneg (bracket w)]

theorem centeredSmallFlux_mean_zero (h : FluxBounds f G H) (e : ExponentialEnergy f c M)
    (R : ℝ) (v : Velocity) (k : Fin 3) :
    (∫ w, centeredSmallFlux f R v w k * f w) = 0 := by
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) k
  have hi := (h.smallFlux_integral_bound e R v).1
  have hj := e.density_integrable.smul_const (smallMeanFlux f R v)
  have iX : Integrable (fun w => f w • centeredSmallFlux f R v w) := by
    simpa only [centeredSmallFlux, smul_sub, Pi.sub_def] using hi.sub hj
  have hx : (∫ w, f w • centeredSmallFlux f R v w) = 0 := by
    simp only [centeredSmallFlux, smul_sub]
    rw [integral_sub hi hj, integral_smul_const, e.mass, one_smul]
    exact sub_self _
  have hp := P.integral_comp_comm iX
  rw [hx, map_zero] at hp
  simpa only [map_smul, smul_eq_mul, mul_comm, P, PiLp.proj_apply] using hp

end FluxBounds
end FengWangKac
