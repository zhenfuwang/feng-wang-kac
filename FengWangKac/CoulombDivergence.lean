import FengWangKac.PairRadial
import FengWangKac.CollisionNumerator

/-!
# Divergence of a Coulomb flux across the collision set

Use a regularized radial weight on the smooth numerator, then take the
limit by domination by the integrable inverse-square singularity.
The particle divergence has zero integral. No boundary term on the
collision diagonal is assumed.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {i j : Fin N} {P : Configuration N → Velocity}

private theorem radial_divergence_integral (hij : i ≠ j)
    (hP : ContDiff ℝ ∞ P) (hk : HasCompactSupport P) {ε : ℝ} (he : 0 < ε) :
    (∫ V, regularWeight ε (separationSq i j V) *
      particleDivergence (fluxNumerator P i j) i V) = 0 := by
  have hs := contDiff_fluxNumerator hP i j
  have hx := compact_fluxNumerator hk i j
  have h := integral_particleDivergence ((contDiff_regularWeight he i j).smul hs)
    hx.smul_left i
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with V
  have hr : 0 < separationSq i j V + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) he
  exact (particleDivergence_separation hij (regularWeight_diff hr) (hs.differentiable (by simp) V)
    (fluxNumerator_orthogonal P i j V)).symm

private theorem regularWeight_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => regularWeight (1 / ((n : ℝ) + 1)) r) atTop
      (𝓝 (regularWeight 0 r)) := by
  have he : Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  exact (he.sqrt.pow 3).inv₀ (pow_ne_zero 3 (sqrt_pos.mpr (by positivity)).ne')

private theorem regularWeight_le {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    regularWeight ε r ≤ regularWeight 0 r := by
  unfold regularWeight
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (sqrt_nonneg _)
    (sqrt_le_sqrt (add_le_add_left he.le _)) 3)

theorem integral_weighted_numerator (hij : i ≠ j)
    (hP : ContDiff ℝ ∞ P) (hk : HasCompactSupport P) :
    (∫ V, (‖V i - V j‖ ^ 3)⁻¹ * particleDivergence (fluxNumerator P i j) i V) = 0 := by
  let g := particleDivergence (fluxNumerator P i j) i
  let f := fun V => (‖V i - V j‖ ^ 3)⁻¹ * g V
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  let F (n : ℕ) (V : Configuration N) := regularWeight (ε n) (separationSq i j V) * g V
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hg : Continuous g :=
    (contDiff_particleDivergence (contDiff_fluxNumerator hP i j) i).continuous
  have hlim : Tendsto (fun n => ∫ V, F n V) atTop (𝓝 (∫ V, f V)) := by
    refine tendsto_integral_of_dominated_convergence (fun V => ‖f V‖)
      (fun n => ((contDiff_regularWeight (he n) i j).continuous.mul hg).aestronglyMeasurable)
      (integrable_divergence_fluxNumerator hij hP hk i).norm ?_ ?_
    · intro n
      filter_upwards [ae_velocities_ne hij] with V hv
      have hr : 0 < separationSq i j V := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) 2
      unfold F f
      rw [norm_mul, norm_mul, ← regularWeight_zero]
      exact mul_le_mul_of_nonneg_right (by
        rw [Real.norm_of_nonneg (by unfold regularWeight; positivity),
          Real.norm_of_nonneg (by unfold regularWeight; positivity)]
        exact regularWeight_le hr (he n)) (norm_nonneg _)
    · filter_upwards [ae_velocities_ne hij] with V hv
      have hr : 0 < separationSq i j V := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) 2
      unfold f
      rw [← regularWeight_zero]
      exact (regularWeight_tendsto hr).mul_const (g V)
  have hz : (fun n => ∫ V, F n V) = fun _ => 0 :=
    funext fun n => radial_divergence_integral hij hP hk (he n)
  rw [hz] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem coulomb_divergence (hij : i ≠ j)
    (hP : ContDiff ℝ ∞ P) (hk : HasCompactSupport P) :
    Integrable (particleDivergence (fun V => coulomb (V i - V j) (P V)) i) ∧
    (∫ V, particleDivergence (fun W => coulomb (W i - W j) (P W)) i V) = 0 := by
  have hfield : (fun V => coulomb (V i - V j) (P V)) =
      fun V => regularWeight 0 (separationSq i j V) • fluxNumerator P i j V := by
    funext V
    rw [regularWeight_zero, coulomb_eq_inv_cube_smul]
  have hdiv : particleDivergence (fun W => coulomb (W i - W j) (P W)) i =ᵐ[volume]
      (fun V => (‖V i - V j‖ ^ 3)⁻¹ * particleDivergence (fluxNumerator P i j) i V) := by
    rw [hfield]
    filter_upwards [ae_velocities_ne hij] with V hv
    have hr : 0 < separationSq i j V := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) 2
    rw [← regularWeight_zero]
    exact particleDivergence_separation hij (regularWeight_diff (by simpa using hr))
      ((contDiff_fluxNumerator hP i j).differentiable (by simp) V)
      (fluxNumerator_orthogonal P i j V)
  exact ⟨(integrable_divergence_fluxNumerator hij hP hk i).congr hdiv.symm,
    (integral_congr_ae hdiv).trans (integral_weighted_numerator hij hP hk)⟩

end FengWangKac
