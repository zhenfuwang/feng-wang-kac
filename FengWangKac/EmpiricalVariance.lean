import FengWangKac.EmpiricalExchange

/-!
# Finite particle fluctuations in terms of the first two marginals

Only the diagonal contributions to the empirical second moment differ
from a sample without replacement. The next estimate retains the errors
of the first and second marginal tests separately.
-/

noncomputable section
open MeasureTheory Real Set
open scoped Topology

namespace FengWangKac.Empirical

variable {N : ℕ} {D : Configuration N → ℝ} {φ : Velocity → ℝ} {a ε : ℝ}

theorem moment_two (hx : ExchangeableDensity D) (hn : 0 ≤ᵐ[volume] D) (hm : (∫ V, D V) = 1)
    (hN : 2 ≤ N) (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1) :
    |(∫ V, (empiricalAverage φ V)^2 * D V) -
      (∫ W, tensorTest (fun _ : Fin 2 => φ) W * marginalDensity hN D W)| ≤ 2 / N := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  simp_rw [sq]
  rw [integral_average_mul hi hc hb (continuous_empiricalAverage hc) (abs_empiricalAverage_le hb)]
  apply average_diff_le (by omega)
  intro i
  let ι : Fin 1 ↪ Fin N := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have h := fresh_label hx hn hm hN ι (ψ := fun _ => φ) (fun _ => hc) (fun _ => hb)
  have he (V : Configuration N) : tensorTest (fun _ : Fin 1 => φ) (V ∘ ι) = φ (V i) := by
    simp [tensorTest,ι]
  simp only [he,Nat.cast_one,mul_one] at h
  simp_rw [show ∀ V : Configuration N, φ (V i) * empiricalAverage φ V = empiricalAverage φ V * φ (V i) from fun V => mul_comm _ _]
  exact h

private theorem integrable_two (hi : Integrable D) (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1) :
    Integrable (fun V => (empiricalAverage φ V)^2 * D V) := by
  simp_rw [sq]
  exact integrable_test hi ((continuous_empiricalAverage hc).mul (continuous_empiricalAverage hc))
    (bounded_product (abs_empiricalAverage_le hb) (abs_empiricalAverage_le hb))

theorem integrable_variance (hi : Integrable D) (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1)
    (a : ℝ) : Integrable (fun V => (empiricalAverage φ V - a)^2 * D V) := by
  have h₁ := integrable_test hi (continuous_empiricalAverage hc) (abs_empiricalAverage_le hb)
  have h₂ := integrable_two hi hc hb
  refine ((h₂.sub (h₁.const_mul (2*a))).add (hi.const_mul (a^2))).congr ?_
  filter_upwards with V
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

/-- Uniform bound at a fixed count and arbitrary target in the unit interval. -/
theorem variance_le (hx : ExchangeableDensity D) (hn : 0 ≤ᵐ[volume] D) (hm : (∫ V, D V) = 1)
    (hN : 2 ≤ N) (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1) (ha : |a| ≤ 1) :
    (∫ V, (empiricalAverage φ V - a)^2 * D V) ≤ 2 / N +
      |(∫ W, tensorTest (fun _ : Fin 2 => φ) W * marginalDensity hN D W) - a^2| +
      2 * |(∫ W, tensorTest (fun _ : Fin 1 => φ) W * marginalDensity (by omega : 1 ≤ N) D W) - a| := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have h₁ := integrable_test hi (continuous_empiricalAverage hc) (abs_empiricalAverage_le hb)
  have h₂ := integrable_two hi hc hb
  have he (V : Configuration N) : (empiricalAverage φ V - a)^2 * D V =
      (empiricalAverage φ V)^2 * D V - 2*a * (empiricalAverage φ V * D V) + a^2 * D V := by
    ring
  simp_rw [he]
  rw [integral_add (h₂.sub' (h₁.const_mul (2*a))) (hi.const_mul (a^2)),
    integral_sub h₂ (h₁.const_mul (2*a)),integral_const_mul,integral_const_mul,hm,
    ← mean_eq hx hi (by omega : 1 ≤ N) hc hb]
  have hu : -a * ((∫ V, empiricalAverage φ V * D V) - a) ≤
      |(∫ V, empiricalAverage φ V * D V) - a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  linarith only [(abs_le.mp (moment_two hx hn hm hN hc hb)).2,hu,
    le_abs_self ((∫ W, tensorTest (fun _ : Fin 2 => φ) W * marginalDensity hN D W) - a^2)]

theorem probability_nonneg (hn : 0 ≤ᵐ[volume] D) (s : Set (Configuration N)) :
    0 ≤ ∫ V in s, D V := integral_nonneg_of_ae (ae_restrict_of_ae hn)

/-- Chebyshev's inequality in the density convention of the paper. -/
theorem probability_le (hn : 0 ≤ᵐ[volume] D) (hi : Integrable D)
    (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1) (a : ℝ) (hε : 0 < ε) :
    (∫ V in {V : Configuration N | ε ≤ |empiricalAverage φ V - a|}, D V) ≤
      (∫ V, (empiricalAverage φ V - a)^2 * D V) / ε^2 := by
  let s := {V : Configuration N | ε ≤ |empiricalAverage φ V - a|}
  have hs : MeasurableSet s := measurableSet_le measurable_const
    ((continuous_empiricalAverage hc).sub continuous_const).abs.measurable
  rw [le_div_iff₀ (by positivity),mul_comm,← integral_const_mul]
  refine le_trans (b := ∫ V in s, (empiricalAverage φ V - a)^2 * D V) ?_
    (setIntegral_le_integral (integrable_variance hi hc hb a) ?_)
  · refine integral_mono_ae (hi.const_mul _).integrableOn
      (integrable_variance hi hc hb a).integrableOn ?_
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hn] with V hv hd
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hε.le (show ε ≤ |empiricalAverage φ V - a| from hv) 2).trans_eq
        (sq_abs _)) hd
  · filter_upwards [hn] with V hv
    exact mul_nonneg (sq_nonneg _) hv

theorem abs_deviation_le (hb : ∀ v, |φ v| ≤ 1) (ha : |a| ≤ 1) (V : Configuration N) :
    |empiricalAverage φ V - a| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (abs_empiricalAverage_le hb V) ha).trans_eq (by norm_num))

theorem integrable_deviation (hi : Integrable D)
    (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1) (ha : |a| ≤ 1) :
    Integrable (fun V => |empiricalAverage φ V - a| * D V) := by
  refine hi.bdd_mul ((continuous_empiricalAverage hc).sub continuous_const).abs.aestronglyMeasurable
    ⟨2,fun V => ?_⟩
  rw [Real.norm_eq_abs,abs_abs]
  exact abs_deviation_le hb ha V

/-- Boundedness upgrades convergence in probability to convergence
in mean, without any common probability space. -/
theorem deviation_le (hn : 0 ≤ᵐ[volume] D) (hm : (∫ V, D V) = 1)
    (hc : Continuous φ) (hb : ∀ v, |φ v| ≤ 1) (ha : |a| ≤ 1) (hε : 0 < ε) :
    (∫ V, |empiricalAverage φ V - a| * D V) ≤ ε +
      2 * (∫ V in {V : Configuration N | ε ≤ |empiricalAverage φ V - a|}, D V) := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  let s := {V : Configuration N | ε ≤ |empiricalAverage φ V - a|}
  have hs : MeasurableSet s := measurableSet_le measurable_const
    ((continuous_empiricalAverage hc).sub continuous_const).abs.measurable
  refine le_trans (b := ∫ V, ε * D V + 2 * s.indicator D V) ?_ ?_
  · refine integral_mono_ae (integrable_deviation hi hc hb ha)
      ((hi.const_mul ε).add ((hi.indicator hs).const_mul 2)) ?_
    filter_upwards [hn] with V hv
    by_cases h : V ∈ s
    · rw [indicator_of_mem h]
      exact (mul_le_mul_of_nonneg_right (abs_deviation_le hb ha V) hv).trans
        (le_add_of_nonneg_left (mul_nonneg hε.le hv))
    · rw [indicator_of_notMem h,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) hv
  · rw [integral_add (hi.const_mul ε) ((hi.indicator hs).const_mul 2),integral_const_mul,
      integral_const_mul,integral_indicator hs,hm,mul_one]

end FengWangKac.Empirical
