import FengWangKac.MollifiedScoreCalculus
import FengWangKac.ParticleMollifierBasic
import FengWangKac.Flux
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mollified particle scores and Gaussian envelopes

At each scale the gradient of a mollified law can be expressed in terms
of the original weak score. This gives pointwise convergence almost
everywhere of the smooth scores at positive density. The support radius
is at most one, so a common pair of Gaussian envelopes persists under
mollification, with a factor four in the energy coefficients.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {A : Configuration N → Configuration N}

theorem HasWeakScore.particleGradient_mollify (ha : HasWeakScore F A)
    (hi : Integrable F) (n : ℕ) (i : Fin N) (V : Configuration N) :
    particleGradient (particleMollify n F) i V =
      particleMollify n (fun W => F W • A W i) V :=
  ha.gradient_convolution hi.locallyIntegrable ((particleBump_smooth n).of_le (by simp))
    (particleBump_compact n) i V

/-- A direct logarithmic derivative formula for one particle. -/
theorem particleGradient_log {V : Configuration N} (hd : DifferentiableAt ℝ F V)
    (hp : F V ≠ 0) (i : Fin N) :
    particleGradient (fun W => log (F W)) i V = (F V)⁻¹ • particleGradient F i V := by
  have hg := hd.hasFDerivAt.log hp
  rw [particleGradient_eq hg.differentiableAt, particleGradient_eq hd, hg.fderiv,
    ContinuousLinearMap.smul_comp, map_smulₛₗ]
  rfl

/-- Convergence of the weighted gradients holds also on the zero set. -/
theorem HasWeakScore.particleGradient_mollify_tendsto (ha : HasWeakScore F A)
    (hi : Integrable F) (i : Fin N) :
    ∀ᵐ V ∂volume, Tendsto (fun n => particleGradient (particleMollify n F) i V)
      atTop (𝓝 (F V • A V i)) := by
  simp_rw [ha.particleGradient_mollify hi]
  exact particleMollify_ae_tendsto (ha.integrable i).locallyIntegrable

/-- The smooth logarithmic gradients converge to the score at almost
every point where the density is nonzero. -/
theorem HasWeakScore.particleGradient_log_mollify_tendsto (ha : HasWeakScore F A)
    (hi : Integrable F) (i : Fin N) :
    ∀ᵐ V ∂volume, F V ≠ 0 →
      Tendsto (fun n => particleGradient (fun W => log (particleMollify n F W)) i V)
        atTop (𝓝 (A V i)) := by
  filter_upwards [particleMollify_ae_tendsto hi.locallyIntegrable,
    ha.particleGradient_mollify_tendsto hi i] with V hV hg hp
  have h := (hV.inv₀ hp).smul hg
  rw [inv_smul_smul₀ hp] at h
  refine h.congr' ?_
  filter_upwards [hV.eventually_ne hp] with n hn
  exact (particleGradient_log
    ((particleMollify_smooth hi.locallyIntegrable n).differentiable (by simp) V) hn i).symm

/-- On the support of any of the mollifiers the two energies are comparable. -/
theorem energy_le_of_unit_distance {V W : Configuration N} (h : ‖V - W‖ ≤ 1) :
    energy V ≤ 4 * energy W := by
  rw [energy, energy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : ‖V i - W i‖ ≤ 1 := (norm_le_pi_norm (V - W) i).trans h
  have hb : bracket (V i) ≤ 2 * bracket (W i) := by
    linarith only [bracket_le_dist_add (V i) (W i), hi, bracket_ge_one (W i)]
  exact (pow_le_pow_left₀ (bracket_pos _).le hb 2).trans_eq (by ring)

/-- Any common bounds valid almost everywhere in a unit neighborhood
are valid pointwise at the center after mollification. -/
theorem particleMollify_bounds (hi : Integrable F) {a b : ℝ} {V : Configuration N}
    (hb : ∀ᵐ W ∂volume, ‖V - W‖ ≤ 1 → a ≤ F W ∧ F W ≤ b) (n : ℕ) :
    a ≤ particleMollify n F V ∧ particleMollify n F V ≤ b := by
  have ik := Integrable.of_integral_ne_zero ((particleBump_shift_mass n V).trans_ne one_ne_zero)
  have ig := particleMollify_integrand hi.locallyIntegrable n V
  have he (x : ℝ) : (∫ W, particleBump n (V - W) * x) = x := by
    rw [integral_mul_const, particleBump_shift_mass, one_mul]
  have hh : ∀ᵐ W ∂volume, particleBump n (V - W) * a ≤ particleBump n (V - W) • F W ∧
      particleBump n (V - W) • F W ≤ particleBump n (V - W) * b := by
    filter_upwards [hb] with W hw
    by_cases hz : particleBump n (V - W) = 0
    · simp [hz]
    have hs : V - W ∈ Function.support (particleBump n) := hz
    rw [particleBump_support, Metric.mem_ball, dist_zero_right] at hs
    have hu : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    obtain ⟨h₁,h₂⟩ := hw (hs.le.trans hu)
    exact ⟨mul_le_mul_of_nonneg_left h₁ (particleBump_nonneg _ _),
      mul_le_mul_of_nonneg_left h₂ (particleBump_nonneg _ _)⟩
  exact ⟨(he a).symm.trans_le (integral_mono_ae (ik.mul_const a) ig (hh.mono fun _ h => h.1)),
    (integral_mono_ae ig (ik.mul_const b) (hh.mono fun _ h => h.2)).trans_eq (he b)⟩

variable {C c D d : ℝ}

/-- Global Gaussian bounds with constants independent of the scale. -/
theorem particleMollify_gaussian (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (hi : Integrable F)
    (hb : ∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W))
    (n : ℕ) (V : Configuration N) :
    d * exp (-(4 * D) * energy V) ≤ particleMollify n F V ∧
      particleMollify n F V ≤ C * exp (-(c / 4) * energy V) := by
  refine particleMollify_bounds hi ?_ n
  filter_upwards [hb] with W hw hdist
  have hrev : ‖W - V‖ ≤ 1 := by rwa [norm_sub_rev]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd.le) hw.1
    linarith only [mul_le_mul_of_nonneg_left (energy_le_of_unit_distance hrev) hD.le]
  · refine hw.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le)
    linarith only [mul_le_mul_of_nonneg_left (energy_le_of_unit_distance hdist) hc.le]

/-- On a given compact set both constants can be fixed before choosing
the density or the mollification scale. -/
theorem particleMollify_compact_bounds (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    {K : Set (Configuration N)} (hK : IsCompact K) :
    ∃ a > (0 : ℝ), ∀ F : Configuration N → ℝ, Integrable F →
      (∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W)) →
      ∀ n : ℕ, ∀ V ∈ K, a ≤ particleMollify n F V ∧ particleMollify n F V ≤ C := by
  obtain ⟨R,hR⟩ := (hK.image contDiff_energy.continuous).bddAbove
  refine ⟨d * exp (-(4 * D) * R), by positivity, ?_⟩
  intro F hi hb n V hV
  obtain ⟨hl,hu⟩ := particleMollify_gaussian hC hc hD hd hi hb n V
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd.le) hl,
    hu.trans (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr ?_))⟩
  · exact mul_le_mul_of_nonpos_left (hR (Set.mem_image_of_mem _ hV)) (neg_nonpos.mpr (by positivity))
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      ((Nat.cast_nonneg N).trans (energy_ge_count V))

end FengWangKac
