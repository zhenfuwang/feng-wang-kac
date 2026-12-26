import FengWangKac.WeakTimeMassCutoff
import FengWangKac.CompactMass

/-!
# Exhaustion by compact tests in the adjoint equation

The time derivative of the truncated mass is tested on the compact
support, where joint smoothness suffices. The adjoint identity then
puts both spatial derivatives on the cutoff. The resulting estimate
is uniform down to time zero because the only global input is the
Gaussian upper envelope.
-/

noncomputable section

open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.WeakTimeMass

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {A α : ℝ}

/-- Adjoint action of the diffusion and its divergence on a compact test. -/
def action (g φ : Velocity → ℝ) (S : Velocity → DiffusionFrame) (v : Velocity) :=
  frameLaplacian (S v) φ v - 4 * ∑ j : Fin 3,
    fderiv ℝ φ v (EuclideanSpace.single j 1) * coulombMoment g v (EuclideanSpace.single j 1)

/-- The spatial integration by parts needed by the time argument. -/
def Identity (f : ℝ → Velocity → ℝ) (σ : ℝ → Velocity → DiffusionFrame) : Prop :=
  ∀ t, 0 < t → ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ v, φ v * (frameLaplacian (σ t v) (f t) v + 8 * π * f t v ^ 2)) =
      ∫ v, f t v * action (f t) φ (σ t) v

private theorem cutoff_smooth (r : ℝ) : ContDiff ℝ ∞ (massCutoff r) :=
  (fluxCutoff_smooth 2).comp (contDiff_const.smul contDiff_id)

theorem spatial (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (t : ℝ) (ht : 0 < t) : ContDiff ℝ ∞ (f t) :=
  contDiffOn_univ.mp (hs.comp (contDiff_prodMk_right t).contDiffOn fun _ _ => ⟨ht,mem_univ _⟩)

theorem weight (h : IsClassicalLandauSolution f σ)
    (hA : 0 < A) (hα : 0 < α)
    (hu : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, f t v ≤ A * exp (-α * ‖v‖ ^ 2))
    (t : ℝ) (ht : 0 < t) : FluxWeight (f t) (A * exp (α / 3) / (α / 3)) (2 * (α / 3)) := by
  refine FluxWeight.of_gaussian (h.space t ht).continuous.aestronglyMeasurable hA.le
    (by positivity) ?_
  filter_upwards [hu t ht.le] with v hv
  rwa [Real.norm_of_nonneg (h.nonneg t ht.le v),show 3 * (α / 3) = α by ring]

private theorem tested_derivative (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (he : Identity f σ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun s => truncatedMass f s r)
      (∫ v, f t v * action (f t) (massCutoff r) (σ t) v) t := by
  let D (s : ℝ) (v : Velocity) := frameLaplacian (σ s v) (f s) v + 8 * π * f s v ^ 2
  have htD (s : ℝ) (hs' : 0 < s) (v : Velocity) :
      HasDerivAt (fun u => f u v) (D s v) s := by
    unfold D
    rw [← h.equation s hs' v]
    exact (h.time s hs' v).hasDerivAt
  have hcD : ContinuousOn (Function.uncurry D) (Ioi 0 ×ˢ univ) := by
    have hd : ContinuousOn (fun z => fderiv ℝ (Function.uncurry f) z ((1 : ℝ),(0 : Velocity)))
        (Ioi 0 ×ˢ univ) :=
      (hs.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) (by simp)).clm_apply
        continuousOn_const
    apply hd.congr
    rintro ⟨s,v⟩ hs'
    have hline : HasDerivAt (fun u => (u,v)) (1,0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s v)
    have hg : DifferentiableAt ℝ (Function.uncurry f) (s,v) :=
      (hs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hs')).differentiableAt (by simp)
    have hder := hg.hasFDerivAt.comp_hasDerivAt s hline
    exact (htD s hs'.1 v).unique hder
  rw [← he t ht (massCutoff r) (cutoff_smooth r) (massCutoff_compact hr)]
  exact (compact_derivative (fun s h' => (h.space s h').continuous) hcD htD
    (cutoff_smooth r).continuous (massCutoff_compact hr) ht).2

private theorem limit {M : ℝ → ℝ → ℝ} (hc : ContinuousOn (Function.uncurry M) (Ici 0 ×ˢ univ))
    {T : ℝ} (hT : 0 ≤ T) {C K : ℝ}
    (hb : ∀ r : ℝ, 0 < r → r ≤ 1 → |M T r - M 0 r| ≤ C * r * K * T) :
    M T 0 = M 0 0 := by
  have hlim (s : ℝ) (hs : 0 ≤ s) : Tendsto (M s) (𝓝[>] 0) (𝓝 (M s 0)) :=
    (parameter_section hc hs).continuousWithinAt
  have hlim' : Tendsto (fun r => C * r * K * T) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hl : Continuous (fun r => C * r * K * T) := by fun_prop
    simpa using (hl.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hbound : |M T 0 - M 0 0| ≤ 0 := by
    apply le_of_tendsto_of_tendsto ((hlim T hT).sub (hlim 0 le_rfl)).abs hlim'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with r hr hr'
    exact hb r hr hr'.le
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)

/-- Mass increments vanish by taking r down to zero in the equation
for the truncated mass. The time-zero mass is arbitrary here. -/
theorem conserved (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hA : 0 < A) (hα : 0 < α)
    (hu : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, f t v ≤ A * exp (-α * ‖v‖ ^ 2))
    (he : Identity f σ) (T : ℝ) (hT : 0 ≤ T) : (∫ v, f T v) = ∫ v, f 0 v := by
  rcases hT.eq_or_lt with rfl | hT
  · rfl
  have hc := truncatedMass_continuous h hα hu
  obtain ⟨C,hC,hb⟩ := action_bound (fluxCutoff_smooth 2) baseCutoff_compact
    (show 0 ≤ A * exp (α / 3) / (α / 3) by positivity)
    (show 0 < 2 * (α / 3) by positivity)
  let G := fun v : Velocity => A * exp (-α * ‖v‖ ^ 2)
  have hg : Integrable G := (gaussian_integrable_velocity hα).const_mul A
  have hl : truncatedMass f T 0 = truncatedMass f 0 0 := by
    refine limit hc hT.le (C := C) (K := ∫ v, G v) (fun r hr hr' => ?_)
    refine scalar_change hT (time_section hc T r) ?_
    intro s hs'
    refine ⟨_,tested_derivative h hs he hr hs'.1,?_⟩
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hg.const_mul _)
    filter_upwards [hu s hs'.1.le] with v hv
    rw [norm_mul,Real.norm_of_nonneg (h.nonneg s hs'.1.le v),mul_comm (f s v)]
    have hw := weight h hA hα hu s hs'.1
    exact mul_le_mul (hb _ hw v _ (h.factor s hs'.1 v) r hr hr') hv
      (h.nonneg s hs'.1.le v) (by positivity)
  simpa only [truncatedMass,massCutoff_zero,one_mul] using hl

end FengWangKac.WeakTimeMass
