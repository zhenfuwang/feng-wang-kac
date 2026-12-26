import FengWangKac.MacroscopicCovariance
import FengWangKac.MacroscopicGaussian
import FengWangKac.ProjectedTests

/-!
# Uniform coercivity in the good region

Lemma 5.2 of Feng and Wang. An affine square bound implies positive
mass by testing the constant function. For each unit eigenvector of Q
we then test at the minimizing intercept. This yields a lower bound
on every eigenvalue, and hence on the sum of the two smallest.
-/

noncomputable section
open scoped InnerProductSpace

namespace FengWangKac

variable {l L c δ : ℝ} {N : ℕ} {f : Velocity → ℝ}

theorem macroForm_mass_kappa {z : MacroMoments} (hc : 0 < c)
    (h : ∀ x : Velocity × ℝ, c * ‖x‖ ^ 2 ≤ macroForm x z) :
    c ≤ macroMass z ∧ c ≤ macroKappa z := by
  have hm : c ≤ macroMass z := by
    simpa [macroForm_apply, macroLinear, macroQuadratic, Prod.norm_def] using h (0,1)
  have he (i : Fin 3) : c ≤ macroEigenvalues z i := by
    let u := (macroCovariance_symmetric z).eigenvectorBasis finrank_euclideanSpace_fin i
    have hu : ‖u‖ = 1 := OrthonormalBasis.norm_eq_one _ i
    have heq : macroEigenvalues z i = ⟪macroCovariance z u, u⟫_ℝ := by
      have hv : macroCovariance z u = macroEigenvalues z i • u :=
        (macroCovariance_symmetric z).apply_eigenvectorBasis finrank_euclideanSpace_fin i
      rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    rw [heq, macroCovariance_form (hc.trans_le hm).ne']
    let x := (u, macroLinear z u / macroMass z)
    have hx : 1 ≤ ‖x‖ := by
      rw [Prod.norm_def]
      exact hu.ge.trans (le_max_left _ _)
    exact (le_mul_of_one_le_right hc.le (one_le_pow₀ hx)).trans (h x)
  exact ⟨hm, (he 1).trans (le_add_of_nonneg_right (hc.le.trans (he 2)))⟩

/-- The conclusions of Lemma 5.2 at one time. The constants are chosen
before the density, so they also apply to a time-dependent family. -/
structure MacroCoercive (f : Velocity → ℝ) (c δ : ℝ) : Prop where
  mass : 2 * c ≤ macroMass (macroMean f)
  kappa : 2 * c ≤ macroKappa (macroMean f)
  near : ∀ z : MacroMoments, dist z (macroMean f) < 2 * δ →
    c ≤ macroMass z ∧ c ≤ macroKappa z

/-- Lemma 5.2, uniformly for all densities with common Gaussian bounds. -/
theorem uniform_macro_coercivity (hl : 0 < l) (hL : 0 < L) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ f, GaussianProfile l L f → MacroCoercive f c δ := by
  obtain ⟨c,hc,δ,hδ,h⟩ := macroForm_uniform hl hL
  refine ⟨c,hc,δ,hδ,?_⟩
  intro f hf
  have hh z hz := macroForm_mass_kappa (mul_pos zero_lt_two hc) (h f hf z hz)
  have hm := hh (macroMean f) (by rw [dist_self]; positivity)
  refine ⟨hm.1,hm.2,?_⟩
  intro z hz
  have hc' : c ≤ 2 * c := by linarith
  exact ⟨hc'.trans (hh z hz).1, hc'.trans (hh z hz).2⟩

/-- The exact coefficient used in the particle coercivity inequality. -/
theorem MacroCoercive.good (h : MacroCoercive f c δ) (hN : 0 < N)
    {V : Configuration N} (hV : V ∈ goodConfigurations f δ N) :
    c ≤ (∑ i, particleWeights V i) / N ∧
    c ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V) := by
  have h' := h.near (macroEmpirical V) hV
  rwa [macroMass_empirical, macroKappa_empirical hN] at h'

/-- Proposition 5.8 applied on the good configurations of Definition 5.3. -/
theorem MacroCoercive.collision (h : MacroCoercive f c δ) (hN : 0 < N)
    {V : Configuration N} (hV : V ∈ goodConfigurations f δ N) (p : Configuration N) :
    c * (∑ i, particleWeights V i * ‖projected (particleWeights V) V p i‖ ^ 2) ≤
      collisionForm V p :=
  (mul_le_mul_of_nonneg_right (h.good hN hV).2
    (Finset.sum_nonneg fun i _ => mul_nonneg (particleWeights_pos V i).le
      (sq_nonneg _))).trans (anisotropic_coercivity V p hN)

theorem measurableSet_goodConfigurations : MeasurableSet (goodConfigurations f δ N) :=
  measurableSet_lt (continuous_macroEmpirical.dist continuous_const).measurable measurable_const

/-- The perpendicular part of Lemma 5.10, using only membership in the
good region to supply the covariance bound. -/
theorem MacroCoercive.projected_bound (h : MacroCoercive f c δ) (hc : 0 < c)
    (hN : 0 < N) {V : Configuration N} (hV : V ∈ goodConfigurations f δ N)
    {ε : ℝ} (hε : 0 < ε) (p C : Configuration N) :
    -(∑ i, ⟪p i, projectedTest V C i⟫_ℝ) ≤ ε * collisionForm V p +
      1 / (4 * ε * c) * ∑ i, (particleWeights V i)⁻¹ * ‖C i‖ ^ 2 :=
  projectedTest_bound V p C hN hε hc (h.good hN hV).2

end FengWangKac
