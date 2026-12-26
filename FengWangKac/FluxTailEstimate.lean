import FengWangKac.FluxTailDefect

/-!
# The large-velocity estimate

Proposition 4.7. The constants are uniform in the particle count, the
velocity threshold, and all densities with the same input bounds.
Regularity of the truncated mean field is explicit in the weak score test.
-/

noncomputable section

open MeasureTheory Real Finset

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {P : Configuration N → Configuration N}
  {f : Velocity → ℝ} {G H K L R ε C c : ℝ}

private theorem mean_tail_le (hN : 0 < N) (hR : 0 < R) (hC : 0 ≤ C)
    (hψ : ∀ v, |largeMeanDefect f R v| ≤ C * (if R < bracket v then bracket v else 0) +
      C * exp (-c * R ^ 2)) (V : Configuration N) :
    -(∑ i, largeMeanDefect f R (V i)) / N ≤
      C / R * (velocityTailSum R V / N) + C * exp (-c * R ^ 2) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have h (v : Velocity) : -largeMeanDefect f R v ≤
      C / R * velocityTailEnergy R v + C * exp (-c * R ^ 2) := by
    refine (neg_le_abs _).trans ((hψ v).trans (add_le_add ?_ le_rfl))
    rw [velocityTailEnergy]
    split
    · rename_i hv
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      nlinarith only [mul_le_mul_of_nonneg_left hv.le
        (mul_nonneg hC (bracket_pos v).le)]
    · simp
  have hs := sum_le_sum (s := univ) fun i _ => h (V i)
  rw [sum_neg_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  refine (div_le_div_of_nonneg_right hs hn.le).trans_eq ?_
  rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hn.ne']
  rfl

private theorem largeDefectDensity_le (h : FluxBounds f G H) (hN : 0 < N) (hε : 0 < ε)
    (hR : 0 < R) (hC : 0 ≤ C) (hs : Function.support F ⊆ lowEnergy K N)
    (hψ : ∀ v, |largeMeanDefect f R v| ≤ C * (if R < bracket v then bracket v else 0) +
      C * exp (-c * R ^ 2)) (P : Configuration N → Configuration N)
    {V : Configuration N} (hv : 0 ≤ F V) :
    largeDefectDensity F P f R V ≤ ε * dissipationDensity F P V +
      ((tailPairConstant G H ε * K + C) / R) * ((velocityTailSum R V * F V) / N) +
        C * exp (-c * R ^ 2) * F V := by
  by_cases hz : F V = 0
  · simp [largeDefectDensity, dissipationDensity, hz]
  have h₁ := h.largePairTerm_le hN hε hR (hs hz) (P V)
  have h₂ := mean_tail_le hN hR hC hψ V
  rw [largeDefectDensity, sub_eq_add_neg, ← neg_div]
  refine (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hv).trans_eq ?_
  unfold dissipationDensity
  ring

private theorem large_integral_le (h : FluxBounds f G H) (hN : 0 < N) (hε : 0 < ε)
    (hR : 0 < R) (hC : 0 ≤ C) (hs : Function.support F ⊆ lowEnergy K N)
    (hψ : ∀ v, |largeMeanDefect f R v| ≤ C * (if R < bracket v then bracket v else 0) +
      C * exp (-c * R ^ 2)) (hp : HasWeakRelativeScore F f P)
    (hF : EntropyPair F (tensorDensity f)) (hJ : ContDiff ℝ 1 (largeMeanFlux f R))
    (hi : Integrable (dissipationDensity F P)) :
    largeVelocityDefect F P f R ≤ ε * dissipation F P +
      ((tailPairConstant G H ε * K + C) / R) * ((∫ V, velocityTailSum R V * F V) / N) +
        C * exp (-c * R ^ 2) := by
  obtain ⟨hd,heq⟩ := hp.largeVelocityDefect_eq hF.integrable_left hs h hJ
  have ht := (velocityTailSum_integrable hF hs R).div_const (N : ℝ)
  let B := (tailPairConstant G H ε * K + C) / R
  have hu := (hi.const_mul ε).add (ht.const_mul B)
  have hv := hF.integrable_left.const_mul (C * exp (-c * R ^ 2))
  rw [heq]
  refine (integral_mono_ae hd (hu.add hv)
    (hF.nonneg.mono fun _ hw => largeDefectDensity_le h hN hε hR hC hs hψ P hw)).trans_eq ?_
  rw [integral_add' hu hv, integral_add' (hi.const_mul ε) (ht.const_mul B), integral_const_mul,
    integral_const_mul, integral_const_mul, hF.mass, mul_one, integral_div]
  rfl

private theorem exp_radius_le {a b : ℝ} (hab : a ≤ b) (R : ℝ) :
    exp (-b * R ^ 2) ≤ exp (-a * R ^ 2) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) (sq_nonneg _))

private theorem combine_tail_errors {B C M θ U c R : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hθ : 0 < θ) (hR : 1 ≤ R) (hU : 0 ≤ U) :
    B / R * ((U + M * exp (-θ * R ^ 2)) / θ) + C * exp (-c * R ^ 2) ≤
      max (B / θ) (B / θ * M + C) * (U / R + exp (-min θ c * R ^ 2)) := by
  have hr := zero_lt_one.trans_le hR
  let E := exp (-min θ c * R ^ 2)
  have h₁ : exp (-θ * R ^ 2) / R ≤ E :=
    (div_le_self (exp_pos _).le hR).trans (exp_radius_le (min_le_left _ _) _)
  have h₂ : exp (-c * R ^ 2) ≤ E := exp_radius_le (min_le_right _ _) _
  calc
    _ = B / θ * (U / R) + (B / θ * M * (exp (-θ * R ^ 2) / R) + C * exp (-c * R ^ 2)) := by
      ring
    _ ≤ B / θ * (U / R) + (B / θ * M * E + C * E) := by gcongr
    _ ≤ _ := by
      rw [← add_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

/-- Proposition 4.7 in score form. The Gaussian convention is the one used
in Assumption 1.2. The exponent is fixed before choosing the fraction of
the dissipation to absorb. -/
theorem large_velocity_estimate (G H K L : ℝ) (hK : 0 ≤ K) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), FluxBounds f G H →
      (∀ᵐ v ∂volume, 0 ≤ f v) → (∫ v, f v) = 1 →
      (∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L)) →
      EntropyPair F (tensorDensity f) → Function.support F ⊆ lowEnergy K N →
      HasWeakRelativeScore F f P → Integrable (dissipationDensity F P) →
      ∀ R : ℝ, 1 ≤ R → ContDiff ℝ 1 (largeMeanFlux f R) →
      largeVelocityDefect F P f R ≤ ε * dissipation F P +
        C * (normalizedEntropy F (tensorDensity f) / R + exp (-c * R ^ 2)) := by
  obtain ⟨C, c, hC, hc, hpoint⟩ := large_velocity_pointwise G H L L⁻¹ hL.le (inv_pos.mpr hL)
  have hθ : 0 < energyTilt L := by unfold energyTilt; positivity
  have hM : 0 ≤ gaussianMomentBound L := by unfold gaussianMomentBound; positivity
  refine ⟨min (energyTilt L) c, lt_min hθ hc, fun ε hε => ?_⟩
  let B := tailPairConstant G H ε * K + C
  let D := max (B / energyTilt L) (B / energyTilt L * gaussianMomentBound L + C)
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left _ _),
    fun {N} hN f F P h hf hm hg hF hs hp hi R hR hJ => ?_⟩
  have hr := zero_lt_one.trans_le hR
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (h.tailPairConstant_nonneg hε) hK) hC.le
  have hfm := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hgauss : ∀ᵐ v ∂volume, ‖f v‖ ≤ L * exp (-L⁻¹ * ‖v‖ ^ 2) := by
    filter_upwards [hf,hg] with v hv hw
    rw [Real.norm_of_nonneg hv, neg_mul, ← div_eq_inv_mul, ← neg_div]
    exact hw
  have hψ := hpoint f h hfm.aestronglyMeasurable hgauss R hr
  refine (large_integral_le h hN hε hr hC.le hs hψ hp hF hJ hi).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (hF.velocity_tail_bound hN hs hL hf hm hg hr) (div_nonneg hB hr.le)) le_rfl).trans ?_
  refine (combine_tail_errors hB hC.le hM hθ hR hF.entropy_nonneg).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ D)
    (add_nonneg (div_nonneg hF.entropy_nonneg hr.le) (exp_pos _).le)

end FengWangKac
