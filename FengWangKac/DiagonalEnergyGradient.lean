import FengWangKac.DiagonalEnergyCutoff
import FengWangKac.Coercivity

/-!
# Derivatives of one diagonal cutoff factor

The two nonzero particle gradients are radial and opposite. The energy
of their own pair vanishes exactly. For all other pairs we use the
scale-independent inverse-separation estimate on each gradient.
-/

noncomputable section
open Real Set Filter
open scoped ContDiff InnerProductSpace

namespace FengWangKac.DiagonalEnergy

variable {N : ℕ} {i j : Fin N}

private def profile (x : ℝ) : ℝ := 1 - bernsteinProfile x ^ 2

private theorem profile_smooth : ContDiff ℝ ∞ profile :=
  contDiff_const.sub (bernsteinProfile_smooth.pow 2)

private theorem profile_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ x → |deriv profile x| * x ≤ M := by
  have hc : Continuous (fun x => |deriv profile x| * x) :=
    (profile_smooth.continuous_deriv (by simp)).abs.mul continuous_id
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro x hx
  rcases le_or_gt x 2 with h | h
  · have hb := hB x ⟨hx,h⟩
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hx)] at hb
    exact hb.trans (le_abs_self _)
  have hm : IsLocalMax profile x := by
    apply Eventually.of_forall
    intro y
    have he : profile x = 1 := by
      simp [profile,bernsteinProfile,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)]
    rw [he]
    exact sub_le_self _ (sq_nonneg _)
  rw [hm.deriv_eq_zero,abs_zero,zero_mul]
  exact abs_nonneg _

private def scaled (n : ℕ) (x : ℝ) : ℝ := profile (1 / radius n ^ 2 * x)

private theorem scaled_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (scaled n)
      (deriv profile (1 / radius n ^ 2 * x) * (1 / radius n ^ 2)) x :=
  ((profile_smooth.differentiable (by simp)) _).hasDerivAt.comp x
    (by simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (1 / radius n ^ 2)))

private theorem scaled_bound {M : ℝ} (hb : ∀ x, 0 ≤ x → |deriv profile x| * x ≤ M)
    (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : |deriv (scaled n) x| * x ≤ M := by
  have ha : 0 ≤ 1 / radius n ^ 2 := by positivity
  rw [(scaled_deriv n x).deriv, abs_mul,abs_of_nonneg ha,mul_assoc]
  exact hb _ (mul_nonneg ha hx)

private theorem first_gradient (hij : i ≠ j) (n : ℕ) (V : Configuration N) :
    particleGradient (factor i j n) i V =
      (2 * deriv (scaled n) (separationSq i j V)) • (V i - V j) :=
  particleGradient_separation (ψ := scaled n) (V := V) hij (scaled_deriv n _).differentiableAt

private theorem factor_symm (i j : Fin N) (n : ℕ) : factor i j n = factor j i n := by
  funext V
  simp only [factor,bernsteinCutoff,radialProfile,norm_sub_rev (V i) (V j)]

/-- The radial null direction eliminates exactly the singularity at the
edge which produced the derivative. -/
theorem factor_self_cost (hij : i ≠ j) (n : ℕ) (V : Configuration N) :
    pairCost V (fun a => particleGradient (factor i j n) a V) i j = 0 := by
  have hsecond : particleGradient (factor i j n) j V =
      (2 * deriv (scaled n) (separationSq j i V)) • (V j - V i) := by
    rw [factor_symm i j,first_gradient hij.symm]
  rw [pairCost,coulomb_quadratic,first_gradient hij,hsecond,← neg_sub (V i) (V j)]
  generalize V i - V j = z
  simp only [map_sub,map_smul,map_neg,cross_self_eq_zero,neg_zero,smul_zero,
    sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div]

private theorem norm_first_gradient {M : ℝ} (hb : ∀ x, 0 ≤ x → |deriv profile x| * x ≤ M)
    (hij : i ≠ j) (n : ℕ) (V : Configuration N) :
    ‖particleGradient (factor i j n) i V‖ ≤ 2 * M * ‖V i - V j‖⁻¹ := by
  rw [first_gradient hij,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  by_cases hz : V i - V j = 0
  · simp [hz]
  rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr hz),mul_assoc,mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (scaled_bound hb n _ (sq_nonneg _)) (by norm_num)

/-- One constant for all radii, particles and configurations. -/
theorem factor_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ i j : Fin N, i ≠ j → ∀ (V : Configuration N) a,
      ‖particleGradient (factor i j n) a V‖ ≤ C * ‖V i - V j‖⁻¹ := by
  obtain ⟨M,hM,hb⟩ := profile_bound
  refine ⟨2 * M,by positivity,?_⟩
  intro n i j hij V a
  by_cases hi : i = a
  · subst a
    exact norm_first_gradient hb hij n V
  by_cases hj : j = a
  · subst a
    rw [factor_symm i j,norm_sub_rev (V i) (V j)]
    exact norm_first_gradient hb hij.symm n V
  have hz : particleGradient (factor i j n) a V = 0 := by
    simp [particleGradient,gradient,factor,Function.update_of_ne hi,Function.update_of_ne hj]
  rw [hz,norm_zero]
  positivity

end FengWangKac.DiagonalEnergy
