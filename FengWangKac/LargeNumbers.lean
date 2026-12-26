import FengWangKac.RareEvent
import FengWangKac.EnergyTail
import FengWangKac.ProjectedTests
import FengWangKac.FluxTruncation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Variational bound and energy-weighted Jensen inequality for Lemma 5.11

We write the exponent in the form b / (2 K R) times the weighted sum.
After Jensen's inequality the coefficient in front of each square is b N.
-/

noncomputable section

open MeasureTheory Real Finset

namespace FengWangKac

variable {N : ℕ} {F G : Configuration N → ℝ}

/-- Donsker–Varadhan inequality for a fixed test, with the paper's entropy per
particle. Finiteness of each integral appears explicitly. -/
theorem EntropyPair.donsker_varadhan (h : EntropyPair F G) (hN : 0 < N)
    {u : Configuration N → ℝ} (iu : Integrable (fun V => u V * F V))
    (iz : Integrable (fun V => exp (u V) * G V)) :
    (∫ V, u V * F V) ≤ N * normalizedEntropy F G + log (∫ V, exp (u V) * G V) := by
  let Z := ∫ V, exp (u V) * G V
  have hZ : 0 < Z := by
    have hp : ∀ᵐ V ∂volume, 0 ≤ exp (u V) * G V :=
      h.pos.mono fun V hv => (mul_pos (exp_pos _) hv).le
    refine (integral_nonneg_of_ae hp).lt_of_ne fun heq => ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae hp iz).mp heq.symm
    have h0 : G =ᵐ[volume] 0 := by
      filter_upwards [hz] with V hv
      exact (mul_eq_zero.mp hv).resolve_left (exp_pos _).ne'
    exact one_ne_zero (h.reference_mass.symm.trans (by simp [integral_congr_ae h0]))
  let W (V : Configuration N) := exp (u V) * G V / Z
  have iW : Integrable W := iz.div_const Z
  have mW : (∫ V, W V) = 1 := by
    rw [show W = _ from rfl, integral_div]
    exact div_self hZ.ne'
  have pW : ∀ᵐ V ∂volume, 0 < W V :=
    h.pos.mono fun V hv => div_pos (mul_pos (exp_pos _) hv) hZ
  have he : entropyDensity F W =ᵐ[volume]
      fun V => entropyDensity F G V + log Z * F V - u V * F V := by
    filter_upwards [h.nonneg, h.pos, pW] with V hv hg hw
    rcases hv.eq_or_lt with hz | hp
    · simp [entropyDensity, ← hz]
    rw [entropyDensity, entropyDensity, log_div hp.ne' hw.ne', log_div hp.ne' hg.ne',
      show W V = _ from rfl, log_div (mul_pos (exp_pos _) hg).ne' hZ.ne',
      log_mul (exp_pos _).ne' hg.ne', log_exp]
    ring
  have iH : Integrable (fun V => entropyDensity F G V + log Z * F V) :=
    h.integrable.add (h.integrable_left.const_mul (log Z))
  have iH' : Integrable (entropyDensity F W) := (iH.sub iu).congr he.symm
  have hH := mul_nonneg (Nat.cast_nonneg N)
    (normalizedEntropy_nonneg h.nonneg pW h.integrable_left iW iH' h.mass mW)
  rw [normalizedEntropy, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne'),
    integral_congr_ae he, integral_sub iH iu,
    integral_add h.integrable (h.integrable_left.const_mul (log Z)),
    integral_const_mul, h.mass, mul_one] at hH
  rw [normalizedEntropy, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]
  exact sub_nonneg.mp hH

variable {K b R : ℝ} {f : Velocity → ℝ}

theorem measurableSet_lowEnergy : MeasurableSet (lowEnergy K N) :=
  measurableSet_le continuous_energy.measurable measurable_const

/-- The test C from Definition 5.9 for the truncated flux. -/
def smallFluxTest (f : Velocity → ℝ) (R : ℝ) (V : Configuration N) : Configuration N :=
  defectTest V (smallFlux f R) (smallMeanFlux f R)

theorem smallFluxTest_zero (hR : 0 < R) {V : Configuration N} {i : Fin N}
    (hi : 2 * R ≤ bracket (V i)) : smallFluxTest f R V i = 0 := by
  simp [smallFluxTest, defectTest, smallMeanFlux, smallFlux, fluxCutoff_zero hR hi]

/-- The unnormalized weighted sum of squares in the estimate of Lemma 5.10. -/
def testSquare (C : Configuration N → Configuration N) (V : Configuration N) :=
  ∑ i, (particleWeights V i)⁻¹ * ‖C V i‖ ^ 2

/-- Exponent after the energy restriction and the weighted Jensen inequality. -/
def singleTestExponent (K b : ℝ) (C : Configuration N → Configuration N)
    (i : Fin N) : Configuration N → ℝ :=
  (lowEnergy K N).indicator fun V => b * N * ‖C V i‖ ^ 2

/-- The original exponent with the same energy restriction. -/
def jointTestExponent (K b R : ℝ) (C : Configuration N → Configuration N) :
    Configuration N → ℝ :=
  (lowEnergy K N).indicator fun V => b / (2 * K * R) * testSquare C V

/-- The particle weights are normalized by the total energy before applying
Jensen. The cutoff then removes one factor of the velocity bracket. -/
theorem energy_weighted_jensen (hN : 0 < N) (hK : 0 < K) (hb : 0 < b) (hR : 0 < R)
    {C : Configuration N → Configuration N}
    (hc : ∀ V i, 2 * R ≤ bracket (V i) → C V i = 0) (V : Configuration N) :
    exp (jointTestExponent K b R C V) ≤
      (∑ i, bracket (V i) ^ 2 * exp (singleTestExponent K b C i V)) / N := by
  have hn : (0 : ℝ) < N := by positivity
  have hE := hn.trans_le (energy_ge_count V)
  let w (i : Fin N) := bracket (V i) ^ 2 / energy V
  have hw (i) (_ : i ∈ (univ : Finset (Fin N))) : 0 ≤ w i :=
    div_nonneg (sq_nonneg _) hE.le
  have hs : ∑ i, w i = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self hE.ne'
  have hj := convexOn_exp.map_sum_le hw hs
    (fun i _ => Set.mem_univ (singleTestExponent K b C i V))
  simp only [smul_eq_mul] at hj
  refine le_trans (exp_le_exp.mpr ?_) (hj.trans ?_)
  · by_cases hv : V ∈ lowEnergy K N
    · have hcap : energy V ≤ K * N := hv
      simp only [jointTestExponent, singleTestExponent, Set.indicator_of_mem hv,
        testSquare, particleWeights, weight, inv_inv, mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : 2 * R ≤ bracket (V i)
      · simp [hc V i hi]
      have hv' := bracket_pos (V i)
      have hbound := mul_le_mul (not_le.mp hi).le hcap hE.le (by positivity)
      unfold w
      calc
        _ = b * bracket (V i) ^ 2 * ‖C V i‖ ^ 2 * (bracket (V i) * energy V) /
            (2 * K * R * energy V) := by field_simp
        _ ≤ b * bracket (V i) ^ 2 * ‖C V i‖ ^ 2 * (2 * R * (K * N)) /
            (2 * K * R * energy V) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity))
            (by positivity)
        _ = _ := by field_simp
    · simp [jointTestExponent, singleTestExponent, Set.indicator_of_notMem hv]
  · rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [show w i = _ from rfl, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hn (energy_ge_count V)

end FengWangKac
