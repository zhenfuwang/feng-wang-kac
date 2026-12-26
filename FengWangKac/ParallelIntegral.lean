import FengWangKac.ParallelRegularity
import FengWangKac.LargeNumbersFlux

/-!
# Integration by parts for the parallel part of the defect

On the support of the particle law we can replace the parallel component
by its C¹ extension, including inside the particle divergence. The weak
relative score then gives the integration by parts in Lemma 5.10.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {P : Configuration N → Configuration N}
  {f : Velocity → ℝ} {G H K R c δ : ℝ}

/-- The two parallel terms in Lemmas 5.10 and 5.12. -/
def parallelDensity (f : Velocity → ℝ) (R : ℝ) (i : Fin N) (V : Configuration N) :=
  particleDivergence (fun W => parallelFlux f R W i) i V +
    ⟪parallelFlux f R V i, logGradient f (V i)⟫_ℝ

def parallelDefect (f : Velocity → ℝ) (R : ℝ) (F : Configuration N → ℝ) :=
  (∑ i, ∫ V, parallelDensity f R i V * F V) / N

/-- The truncated test is bounded on the energy branch, including where
two velocities coincide. -/
theorem FluxBounds.smallFluxTest_bounded (h : FluxBounds f G H)
    (hJ : Continuous (smallMeanFlux f R)) (K : ℝ) (i : Fin N) :
    ∃ C : ℝ, ∀ V ∈ lowEnergy K N, ‖smallFluxTest f R V i‖ ≤ C := by
  have hX : Continuous (fun V : Configuration N => smallMeanFlux f R (V i)) :=
    hJ.comp (continuous_apply i)
  obtain ⟨A,hA⟩ := (lowEnergy_isCompact K N).exists_bound_of_continuousOn hX.continuousOn
  refine ⟨(N : ℝ)⁻¹ * ((3 * G + 5 * H) * (K * N)) + A, ?_⟩
  intro V hV
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hA V hV))
  rw [norm_smul, norm_inv, Real.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine le_trans (sum_le_sum (fun j _ => h.smallFlux_right R (V i) (V j))) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (show energy V ≤ K * N from hV)
    (by linarith [h.gradient_nonneg, h.hessian_nonneg])

theorem FluxBounds.integrable_smallSquare (h : FluxBounds f G H) (hi : Integrable f)
    (hJ : Continuous (smallMeanFlux f R)) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (i : Fin N) :
    Integrable (fun V => (particleWeights V i)⁻¹ * ‖smallFluxTest f R V i‖ ^ 2 * F V) := by
  obtain ⟨C,hC⟩ := h.smallFluxTest_bounded hJ K i
  have hw : Continuous (fun V : Configuration N => (particleWeights V i)⁻¹) :=
    (contDiff_particleWeights i).continuous.inv₀ (fun V => (particleWeights_pos V i).ne')
  have hm := hw.measurable.mul ((h.measurable_smallFluxTest hi R i).norm.pow_const 2)
  refine ((integrable_mul_lowEnergy hF hs hw).norm.mul_const (C ^ 2)).mono'
    (hm.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  filter_upwards with V
  by_cases hz : F V = 0
  · simp [hz]
  rw [mul_right_comm, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC V (hs hz)) _)
    (norm_nonneg _)

namespace HasWeakRelativeScore

theorem integrable_small_test_on_energy (hp : HasWeakRelativeScore F f P)
    (hs : Function.support F ⊆ lowEnergy K N) (h : FluxBounds f G H) (hi : Integrable f)
    (hJ : Continuous (smallMeanFlux f R)) (i : Fin N) :
    Integrable (fun V => ⟪P V i, smallFluxTest f R V i⟫_ℝ * F V) := by
  obtain ⟨C,hC⟩ := h.smallFluxTest_bounded hJ K i
  exact hp.integrable_pairing hs i (h.measurable_smallFluxTest hi R i).aestronglyMeasurable hC

/-- The parallel identity applies to densities with a weak score,
including densities that vanish on a subset of the good region. -/
theorem parallel (hp : HasWeakRelativeScore F f P)
    (hN : 0 < N) (hF : Integrable F) (hs : Function.support F ⊆ lowEnergy K N)
    (hg : Continuous (logGradient f)) (hJ : ContDiff ℝ 1 (smallMeanFlux f R))
    (hc : 0 < c) (hm : MacroCoercive f c δ)
    (hgood : ∀ᵐ V ∂volume, F V ≠ 0 → V ∈ goodConfigurations f δ N) (i : Fin N) :
    Integrable (fun V => parallelDensity f R i V * F V) ∧
    Integrable (fun V => ⟪P V i, parallelFlux f R V i⟫_ℝ * F V) ∧
    (∫ V, parallelDensity f R i V * F V) =
      -(∫ V, ⟪P V i, parallelFlux f R V i⟫_ℝ * F V) := by
  let X := smoothParallelFlux f R c i
  have hX : ContDiff ℝ 1 X := contDiff_smoothParallelFlux hN hJ c i
  let D := fun V => (particleDivergence X i V + ⟪X V, logGradient f (V i)⟫_ℝ) * F V
  have hD : Integrable D := integrable_mul_lowEnergy hF hs
    ((continuous_particleDivergence hX i).add (hX.continuous.inner (hg.comp (continuous_apply i))))
  obtain ⟨C,hC⟩ := (lowEnergy_isCompact K N).exists_bound_of_continuousOn hX.continuous.continuousOn
  have hB := hp.integrable_pairing hs i hX.continuous.aestronglyMeasurable hC
  have he : D =ᵐ[volume] fun V => parallelDensity f R i V * F V := by
    filter_upwards [hgood] with V hv
    by_cases hz : F V = 0
    · simp [D,hz]
    have hl := smoothParallelFlux_eq f R hN hc (hm.good hN (hv hz)).2 i
    unfold D X parallelDensity
    rw [particleDivergence_congr hl, hl.eq_of_nhds]
  have hb : (fun V => ⟪P V i, X V⟫_ℝ * F V) =ᵐ[volume]
      fun V => ⟪P V i, parallelFlux f R V i⟫_ℝ * F V := by
    filter_upwards [hgood] with V hv
    by_cases hz : F V = 0
    · simp [hz]
    unfold X
    rw [(smoothParallelFlux_eq f R hN hc (hm.good hN (hv hz)).2 i).eq_of_nhds]
  refine ⟨hD.congr he, hB.congr hb, ?_⟩
  rw [← integral_congr_ae he, ← integral_congr_ae hb]
  exact hp.test hs i hX

end HasWeakRelativeScore
end FengWangKac
