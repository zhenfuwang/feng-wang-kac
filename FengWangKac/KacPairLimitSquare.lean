import FengWangKac.ParticleMollifierProduct
import FengWangKac.KacMollifiedFluxLocal

/-!
# Uniform square bounds for a localized pair flux

An upper bound on the density converts the Fisher bound into an L²
bound on its distributional gradient. On a compact set of distinct
configurations the Coulomb matrix preserves this estimate up to a
fixed factor determined by the separation of the particles.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.KacPairLimit

variable {N : ℕ} {F χ : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {K L : Set (Configuration N)} {i j : Fin N} {C B : ℝ}

def scoreField (F : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (i j : Fin N) (V : Configuration N) := F V • A V i - F V • A V j

def cutoffField (χ : Configuration N → ℝ) (i j : Fin N) (V : Configuration N) :=
  particleGradient χ i V - particleGradient χ j V

theorem cutoff_mem (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (i j : Fin N) :
    MemLp (cutoffField χ i j) 2 volume := by
  have hm (k : Fin N) : MemLp (particleGradient χ k) 2 volume :=
    (contDiff_particleGradient hχ k).continuous.memLp_of_hasCompactSupport
      (compact_particleGradient (hχ.differentiable (by simp)) hk k)
  exact (hm i).sub (hm j)

theorem score_bound (hC : 0 < C) (ha : HasWeakScore F A)
    (hf : ∀ᵐ V ∂volume, 0 ≤ F V ∧ F V ≤ C)
    (hi : ∀ k, Integrable (fun V => ‖A V k‖ ^ 2 * F V) ∧
      (∫ V, ‖A V k‖ ^ 2 * F V) ≤ B) (i j : Fin N) :
    MemLp (scoreField F A i j) 2 volume ∧
      (∫ V, ‖scoreField F A i j V‖ ^ 2) ≤ 4 * C * B := by
  let D (k : Fin N) := fun V => ‖A V k‖ ^ 2 * F V
  have hD (k : Fin N) : Integrable (D k) := (hi k).1
  have he : ∀ᵐ V ∂volume,
      ‖scoreField F A i j V‖ ^ 2 ≤ 2 * C * (D i V + D j V) := by
    filter_upwards [hf] with V hv
    have h (k : Fin N) : ‖F V • A V k‖ ^ 2 ≤ C * D k V := by
      rw [norm_smul,Real.norm_of_nonneg hv.1,mul_pow]
      unfold D
      convert mul_le_mul_of_nonneg_right hv.2 (mul_nonneg (sq_nonneg ‖A V k‖) hv.1)
        using 1
      ring
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F V • A V i) (F V • A V j)) 2
    unfold scoreField
    linarith only [h i,h j,hnorm,sq_nonneg (‖F V • A V i‖ - ‖F V • A V j‖)]
  have hs : AEStronglyMeasurable (scoreField F A i j) volume :=
    (ha.integrable i).aestronglyMeasurable.sub (ha.integrable j).aestronglyMeasurable
  have ht := ((hD i).add (hD j)).const_mul (2 * C)
  have hu : Integrable (fun V => ‖scoreField F A i j V‖ ^ 2) := by
    refine ht.mono' (hs.norm.aemeasurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [he] with V hv
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm hs).mpr hu,(integral_mono_ae hu ht he).trans ?_⟩
  rw [integral_const_mul,integral_add' (hD i) (hD j)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hi i).2 (hi j).2)
    (by positivity : 0 ≤ 2 * C)).trans_eq (by ring)

theorem separation (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W) (hij : i ≠ j) :
    ∃ T ≥ (0 : ℝ), ∀ V ∈ L, ‖V i - V j‖⁻¹ ≤ T := by
  have hc : ContinuousOn (fun W : Configuration N => ‖W i - W j‖⁻¹) L :=
    ((continuous_apply i).sub (continuous_apply j)).norm.continuousOn.inv₀ fun W hw =>
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hs W hw).ne hij))
  obtain ⟨T,hT⟩ := hL.exists_bound_of_continuousOn hc
  exact ⟨|T|,abs_nonneg _,fun V hv => (le_abs_self _).trans
    ((hT V hv).trans (le_abs_self T))⟩

theorem flux_bound (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hij : i ≠ j) (ha : HasWeakScore F A)
    {T : ℝ} (ht : 0 ≤ T) (hT : ∀ V ∈ L, ‖V i - V j‖⁻¹ ≤ T)
    {P : ℝ} (hg : MemLp (scoreField F A i j) 2 volume)
    (hb : (∫ V, ‖scoreField F A i j V‖ ^ 2) ≤ P) :
    MemLp (localPairFlux L F A i j) 2 volume ∧
      (∫ V, ‖localPairFlux L F A i j V‖ ^ 2) ≤ T ^ 2 * P := by
  have he (V : Configuration N) :
      ‖localPairFlux L F A i j V‖ ^ 2 ≤ T ^ 2 * ‖scoreField F A i j V‖ ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    by_cases hv : V ∈ L
    · rw [localPairFlux,indicator_of_mem hv,norm_smul,scoreField,← smul_sub,norm_smul]
      refine (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _)).trans ?_
      rw [div_eq_mul_inv,← mul_assoc,mul_comm T]
      exact mul_le_mul_of_nonneg_left (hT V hv) (by positivity)
    · rw [localPairFlux,indicator_of_notMem hv,norm_zero]
      positivity
  have hm := (ha.integrable_localPairFlux hL hs hij).aestronglyMeasurable
  have hi := ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).const_mul (T ^ 2)
  have hu : Integrable (fun V => ‖localPairFlux L F A i j V‖ ^ 2) := by
    refine hi.mono' (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with V
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he V
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr hu,(integral_mono hu hi he).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

end FengWangKac.KacPairLimit
