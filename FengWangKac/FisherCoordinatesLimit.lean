import FengWangKac.FisherCoordinates
import FengWangKac.RotationKernelBound

/-!
# Removing the regularization in centered coordinates

The product of the two cutoffs and the regularized kernel times the
cube of the radius lies in [0,1]. Away from the zero relative velocity
it tends to one. Thus any integrable density in the original velocity
pair provides its own majorant after the linear change of variables.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped Topology

namespace FengWangKac.Rotation

variable {s : ℝ} {g : Velocity × Velocity → ℝ}

private theorem mask_continuous (v : Velocity) : Continuous (fun s => mask s v) :=
  ((fluxCutoff_smooth 2).continuous.comp (continuous_id.smul continuous_const)).pow 2

theorem kernel_zero (r : Velocity) : kernel 0 r = (‖r‖ ^ 3)⁻¹ := by
  rw [kernel,shell,massCutoff_zero,one_pow,one_mul,core_zero]

theorem kernel_tendsto {r : Velocity} (hr : r ≠ 0) :
    Tendsto (fun s => kernel s r) (𝓝[>] 0) (𝓝 ((‖r‖^3)⁻¹)) := by
  have hc : ContinuousAt (fun s => core s r) 0 :=
    (continuousAt_id.add continuousAt_const).rpow_const
      (Or.inl (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)))
  have hk : ContinuousAt (fun s => kernel s r) 0 :=
    continuousAt_const.mul ((mask_continuous r).continuousAt.mul hc)
  rw [← kernel_zero]
  exact hk.continuousWithinAt

private theorem masked_norm (hs : 0 < s) (c r : Velocity) (a : ℝ) :
    ‖mask s c * (kernel s r * (‖r‖^3 * a))‖ ≤ ‖a‖ := by
  rw [← mul_assoc (kernel s r),norm_mul,norm_mul,
    Real.norm_of_nonneg ((mask_weight hs).nonneg _),
    Real.norm_of_nonneg (mul_nonneg ((kernel_weight hs).nonneg _) (by positivity)),← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (mul_nonneg ((kernel_weight hs).nonneg _) (by positivity))
      (mask_le s c)).trans (kernel_mul_cube_le hs r))

theorem masked_integrable (hs : 0 < s) (hg : Integrable g) :
    Integrable (fun z : Velocity × Velocity =>
      mask s z.1 * (kernel s z.2 * (‖z.2‖^3 * g z))) (volume.prod volume) := by
  have hc : Continuous (fun z : Velocity × Velocity => mask s z.1) :=
    (mask_weight hs).smooth.continuous.comp continuous_fst
  have hr : Continuous (fun z : Velocity × Velocity => kernel s z.2) :=
    (kernel_weight hs).smooth.continuous.comp continuous_snd
  refine hg.norm.mono' (hc.aestronglyMeasurable.mul (hr.aestronglyMeasurable.mul
    ((continuous_snd.norm.pow 3).aestronglyMeasurable.mul hg.aestronglyMeasurable))) ?_
  exact ae_of_all _ fun z => masked_norm hs _ _ _

theorem masked_integral_tendsto (hg : Integrable g) :
    Tendsto (fun s : ℝ => ∫ c, ∫ r, mask s c * (kernel s r * (‖r‖^3 * g (c,r))))
      (𝓝[>] 0) (𝓝 (∫ z, g z)) := by
  let F := fun (s : ℝ) (z : Velocity × Velocity) =>
    mask s z.1 * (kernel s z.2 * (‖z.2‖^3 * g z))
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have ht : Tendsto (fun s => ∫ z, F s z ∂volume.prod volume)
      (𝓝[>] 0) (𝓝 (∫ z, g z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := g) (fun z => ‖g z‖)
      (hs.mono fun s h => (masked_integrable h hg).aestronglyMeasurable)
      (hs.mono fun s h => ae_of_all _ fun z => masked_norm h _ _ _) hg.norm ?_
    have hne : ∀ᵐ z : Velocity × Velocity ∂volume.prod volume, z.2 ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae ((ae_velocity_ne 0).mono fun _ h => h.symm)
    filter_upwards [hne] with z hz
    have hm : Tendsto (fun s => mask s z.1) (𝓝[>] 0) (𝓝 1) := by
      have h : mask 0 z.1 = 1 := by rw [mask,massCutoff_zero,one_pow]
      rw [← h]
      exact (mask_continuous z.1).continuousWithinAt
    have h := hm.mul ((kernel_tendsto hz).mul_const (‖z.2‖^3 * g z))
    rw [one_mul,inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))] at h
    exact h
  refine ht.congr' (hs.mono fun s h => ?_)
  exact integral_prod _ (masked_integrable h hg)

theorem centered_integral_tendsto (hg : Integrable g) :
    Tendsto (fun s : ℝ => ∫ c, ∫ r, mask s c * (kernel s r * (‖r‖^3 * g (c+r,c-r))))
      (𝓝[>] 0) (𝓝 ((∫ z, g z)/8)) := by
  rw [← centered_integral_prod hg]
  exact masked_integral_tendsto (centered_integrable hg)

end FengWangKac.Rotation
