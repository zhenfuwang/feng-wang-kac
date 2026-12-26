import FengWangKac.MomentGrowthKinetic

/-!
# Compact kinetic tests

The angularly symmetrized kinetic kernel integrates to zero. The
compact cutoff perturbs the adjoint action by at most a constant
times the scale and the squared Japanese bracket.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.MomentGrowth

open WeakTimeMass Bernstein

variable {g : Velocity → ℝ} {σ : Velocity → DiffusionFrame} {B a : ℝ}

def kineticTest (r : ℝ) (v : Velocity) := power 2 v * massCutoff r v

theorem kineticTest_smooth (r : ℝ) : ContDiff ℝ ∞ (kineticTest r) :=
  (power_smooth _).mul (cutoff_smooth _)

theorem kineticTest_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (kineticTest r) :=
  (massCutoff_compact hr).mul_left

private theorem mixed (p v : Velocity) (S : DiffusionFrame) :
    |frameBilinear S (gradient (power 2) v) p| ≤
      2 * bracket v * ‖p‖ * frameTrace S := by
  have hv := bracket_pos v
  unfold frameBilinear frameTrace
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [gradient_inner,D,kinetic_first,abs_mul,abs_mul,abs_of_nonneg zero_le_two]
  have hi := (abs_real_inner_le_norm v (S i)).trans
    (mul_le_mul_of_nonneg_right (norm_le_bracket v) (norm_nonneg _))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hi zero_le_two)
    (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem kinetic_approximation (hB : 0 ≤ B) (ha : 0 < a) :
    ∃ M ≥ (0:ℝ), ∀ g : Velocity → ℝ, FluxWeight g B a →
      (∀ v p, Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * g w)) →
      ∀ σ : Velocity → DiffusionFrame,
        (∀ v p, frameQuadratic (σ v) p = landauQuadratic g v p) →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ v,
          |action g (kineticTest r) σ v - action g (power 2) σ v| ≤
            M * r * bracket v ^ 2 := by
  obtain ⟨P,hP,hp⟩ := WeakTimeMass.action_bound (fluxCutoff_smooth 2) baseCutoff_compact hB ha
  obtain ⟨Q,hQ,hq⟩ := cutoff_gradient
  have hE := fluxEnvelopeMass_nonneg ha
  refine ⟨P + 40 * B * fluxEnvelopeMass a + 24 * Q * B * fluxEnvelopeMass a,by positivity,?_⟩
  intro g hw hq' σ hσ r hr hr' v
  have hv := bracket_pos v
  have he : |action g (massCutoff r) σ v| ≤ P * r := by
    rw [← Real.norm_eq_abs]
    exact hp g hw v _ (hσ v) r hr hr'
  have htr : frameTrace (σ v) ≤ 3 * (2 * B * fluxEnvelopeMass a) := by
    rw [frameTrace_eq_sum_basis]
    calc
      _ ≤ ∑ _ : Fin 3, 2 * B * fluxEnvelopeMass a := by
        refine sum_le_sum fun i _ => ?_
        rw [hσ]
        refine (le_abs_self _).trans ((hw.landau_upper v _).trans ?_)
        rw [EuclideanSpace.norm_single,norm_one,one_pow,mul_one]
        exact div_le_self (by positivity) (bracket_ge_one v)
      _ = _ := by simp
  have hi : |action g (power 2) σ v| ≤ 40 * B * fluxEnvelopeMass a := by
    rw [kinetic_action hw hq' hσ,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((fluxEnvelope_integrable ha v).const_mul _)
      (kinetic_majorant hw v)).trans_eq ?_
    rw [integral_const_mul,integral_fluxEnvelope ha]
  have h₁ := mul_le_mul_of_nonneg_left he (sq_nonneg (bracket v))
  have h₂ := mul_le_mul (cutoff_diff hr v) hi (abs_nonneg _) (by positivity)
  have h₃ := (mixed (gradient (massCutoff r) v) v (σ v)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hq r hr v) (by positivity))
      htr (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have h₄ := mul_le_mul_of_nonneg_right
    (le_self_pow₀ (bracket_ge_one v) (by decide : (2:ℕ) ≠ 0))
    (by positivity : 0 ≤ r * (40 * B * fluxEnvelopeMass a + 24 * Q * B * fluxEnvelopeMass a))
  have hg : action g (kineticTest r) σ v - action g (power 2) σ v =
      power 2 v * action g (massCutoff r) σ v +
      (massCutoff r v - 1) * action g (power 2) σ v +
      2 * frameBilinear (σ v) (gradient (power 2) v) (gradient (massCutoff r) v) := by
    unfold kineticTest
    rw [action_product (power_smooth _) (cutoff_smooth _)]
    ring
  rw [hg]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul (massCutoff r v - 1),abs_mul 2,abs_of_nonneg (zero_le_two : (0:ℝ) ≤ 2),
    power,abs_of_nonneg (sq_nonneg _)]
  linarith only [h₁,h₂,h₃,h₄]

end FengWangKac.MomentGrowth
