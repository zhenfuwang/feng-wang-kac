import FengWangKac.SharpSmoothMarginalPower
import FengWangKac.Renyi
import Mathlib.Analysis.MeanInequalities

/-!
# A power estimate after replacing the reference

Interpolating the full p-th likelihood moment with the order-two
Rényi moment gives exponent 2p/(1+p) for the first marginal.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp

variable {N : ℕ} {F : Configuration N → ℝ} {f g : Velocity → ℝ} {p : ℝ}

def transferPower (p : ℝ) := 2*p/(1+p)

theorem transferPower_gt (hp : 1 < p) : 1 < transferPower p := by
  have hp' := zero_lt_one.trans hp
  rw [transferPower,lt_div_iff₀ (by positivity)]
  linarith

private theorem power_mix {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) (hp : 1 < p) :
    z * (x/z)^transferPower p ≤ y * (x/y)^p + y * (y/z) := by
  have hp' := zero_lt_one.trans hp
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_div,zero_div,Real.zero_rpow (zero_lt_one.trans (transferPower_gt hp)).ne',
      Real.zero_rpow hp'.ne',mul_zero,mul_zero]
    positivity
  let u := 2/(1+p)
  let v := (p-1)/(1+p)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := div_pos (sub_pos.mpr hp) (by positivity)
  have he : u + v = 1 := by unfold u v; field_simp;ring
  let A := y * (x/y)^p
  let B := y * (y/z)
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hw := Real.geom_mean_le_arith_mean2_weighted hu.le hv.le ha.le hb.le he
  have hlog : log (z * (x/z)^transferPower p) = log (A ^ u * B ^ v) := by
    unfold A B
    rw [log_mul hz.ne' (by positivity), log_rpow (div_pos hx hz),
      log_mul (by positivity) (by positivity),log_rpow ha,log_rpow hb,log_mul hy.ne' (by positivity),
      log_rpow (div_pos hx hy),log_mul hy.ne' (by positivity),
      log_div hx.ne' hz.ne',log_div hx.ne' hy.ne',log_div hy.ne' hz.ne']
    unfold u v transferPower
    field_simp
    ring
  have hh := congrArg exp hlog
  rw [exp_log (by positivity),exp_log (by positivity)] at hh
  exact hh.trans_le (hw.trans (add_le_add
    (mul_le_of_le_one_left ha.le (by linarith)) (mul_le_of_le_one_left hb.le (by linarith))))

theorem power_switch (h : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hg : PositiveDensity g) (hp : 1 < p)
    (hi : Integrable (powerDensity F (tensorDensity f) p))
    (hj : Integrable (renyiIntegrand 1 f g)) (hn : 1 ≤ N) :
    let D := powerDensity (marginalDensity hn F) (tensorDensity g) (transferPower p)
    Integrable D ∧ (∫ x, D x) ≤
      (∫ V, powerDensity F (tensorDensity f) p V) + renyiMoment 1 f g := by
  intro D
  let A := powerDensity (marginalDensity hn F) (tensorDensity f) p
  let B := tensorDensity (N := 1) (renyiIntegrand 1 f g)
  obtain ⟨ha,he⟩ := power_marginal h hf hn hp.le hi
  have hb : Integrable B := tensorDensity_integrable hj
  have hw : ∀ᵐ x ∂volume, 0 ≤ D x ∧ D x ≤ A x + B x := by
    filter_upwards [(h.marginal hf hn).nonneg] with x hx
    have ht := tensorDensity_pos hg.pos x
    have ht' := tensorDensity_pos hf.pos x
    refine ⟨mul_nonneg ht.le (Real.rpow_nonneg (div_nonneg hx ht.le) _),?_⟩
    unfold B
    rw [tensorDensity_renyiIntegrand hf hg,one_mul,exp_log (div_pos ht' ht)]
    exact power_mix hx ht' ht hp
  have hd : Integrable D := by
    have hm := (h.marginal hf hn).integrable_left.aemeasurable
    have hm' := (tensorDensity_integrable (N := 1) hg.integrable).aemeasurable
    refine (ha.add'' hb).mono' (hm'.mul ((hm.div hm').pow_const (transferPower p))
      |>.aestronglyMeasurable) ?_
    filter_upwards [hw] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  refine ⟨hd,(integral_mono_ae hd (ha.add'' hb) (hw.mono fun _ hx => hx.2)).trans ?_⟩
  rw [integral_add ha hb]
  refine add_le_add he (le_of_eq ?_)
  unfold B
  rw [integral_tensorDensity,pow_one]
  rfl

end FengWangKac.Sharp
