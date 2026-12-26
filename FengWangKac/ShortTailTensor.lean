import FengWangKac.ShortTailComparison

/-!
# Pointwise product control above the energy threshold of Lemma 3.2

At every time the unnormalized high branch is bounded by exp(−2N)
times a fixed Gaussian probability product. A full exponential energy
weight is left over for moments of arbitrary order.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortTail

variable {N : ℕ} {L : ℝ} {F : ℝ → Configuration N → ℝ}

def reference (L : ℝ) (x : Velocity) :=
  (L * exp (2 * energyTilt L) / gaussianMomentBound L) * exp (-(2 * energyTilt L) * ‖x‖^2)

theorem tilt_pos (hL : 0 < L) : 0 < energyTilt L := by unfold energyTilt; positivity

theorem moment_pos (hL : 0 < L) : 0 < gaussianMomentBound L := by
  have := tilt_pos hL
  unfold gaussianMomentBound
  positivity

theorem reference_pos (hL : 0 < L) (x : Velocity) : 0 < reference L x :=
  mul_pos (div_pos (mul_pos hL (exp_pos _)) (moment_pos hL)) (exp_pos _)

theorem reference_mass (hL : 0 < L) : (∫ x, reference L x) = 1 := by
  have hp := mul_pos zero_lt_two (tilt_pos hL)
  unfold reference
  rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm hp,div_mul_eq_mul_div]
  exact div_self (moment_pos hL).ne'

theorem reference_integrable (hL : 0 < L) : Integrable (reference L) :=
  Integrable.of_integral_ne_zero ((reference_mass hL).trans_ne one_ne_zero)

theorem tilted (hL : 0 < L) (x : Velocity) :
    tiltedDensity (2 * energyTilt L) (upper L) x = gaussianMomentBound L * reference L x := by
  unfold tiltedDensity upper reference
  rw [bracket_sq,← mul_assoc (gaussianMomentBound L),← mul_div_assoc,mul_div_cancel_left₀ _ (moment_pos hL).ne']
  rw [mul_left_comm,mul_assoc L,← exp_add,← exp_add]
  unfold energyTilt
  ring_nf

theorem tensor_tilted (hL : 0 < L) (V : Configuration N) :
    exp (2 * energyTilt L * energy V) * tensorDensity (upper L) V =
      gaussianMomentBound L ^ N * tensorDensity (reference L) V := by
  change (fun W => exp (2 * energyTilt L * energy W) * tensorDensity (upper L) W) V = _
  rw [← tensorDensity_tilted]
  simp only [tensorDensity,tilted hL,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem decay (hL : 0 < L) (V : Configuration N)
    (h : (energyThreshold L - 1)*N ≤ energy V) :
    exp (energyTilt L * energy V) * tensorDensity (upper L) V ≤
      exp (-2 * (N:ℝ)) * tensorDensity (reference L) V := by
  have hp := tilt_pos hL
  have hK : energyTilt L * (energyThreshold L - 1) = gaussianMomentBound L + 2 := by
    unfold energyThreshold
    rw [add_sub_cancel_left,← mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']
  have hbound : exp (-(energyTilt L * energy V)) * gaussianMomentBound L ^ N ≤
      exp (-2 * (N:ℝ)) := by
    have hm : gaussianMomentBound L ≤ exp (gaussianMomentBound L) :=
      (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (moment_pos hL).le hm N)
      (exp_pos _).le).trans ?_
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    have ht := mul_le_mul_of_nonneg_left h hp.le
    rw [← mul_assoc,hK] at ht
    linarith only [ht]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hbound
    (tensorDensity_pos (reference_pos hL) V).le)
  rw [mul_assoc,← tensor_tilted hL,← mul_assoc,← exp_add]
  ring_nf

theorem weighted_bound {a : InitialBounds} {f : Velocity → ℝ}
    (hF : IsWeakKacSolution F) (hn : 0 < N) (hf : InitialDensity a f)
    (hi : F 0 =ᵐ[volume] tensorDensity f) (ht : ℝ → ℝ)
    (hb : ∀ x, 0 ≤ x → ht x ∈ Set.Icc 0 1)
    (hone : ∀ x, 0 ≤ x → x ≤ energyThreshold a.L₀ - 1 → ht x = 1)
    (t : ℝ) (ht' : 0 ≤ t) :
    ∀ᵐ V ∂volume, exp (energyTilt a.L₀ * energy V) * ((1 - energyCutoff ht V) * F t V) ≤
      exp (-2 * (N:ℝ)) * tensorDensity (reference a.L₀) V := by
  have hL := a.gaussian_pos
  filter_upwards [hF.product_upper hn hf hi t ht',hF.nonneg t ht'] with V hu hp
  have hE := div_nonneg ((Nat.cast_nonneg N).trans (energy_ge_count V)) (Nat.cast_nonneg N)
  by_cases h : (energyThreshold a.L₀ - 1)*N ≤ energy V
  · refine le_trans ?_ (decay hL V h)
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hp
      (sub_le_self _ (hb _ hE).1)).trans hu) (exp_pos _).le
  · rw [energyCutoff,hone _ hE ((div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
      (le_of_not_ge h)),sub_self,zero_mul,mul_zero]
    exact mul_nonneg (exp_pos _).le (tensorDensity_pos (reference_pos hL) V).le

end FengWangKac.ShortTail
