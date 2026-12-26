import FengWangKac.SharpTailPower

/-!
# Exponential moments of the tilted particle laws

One quarter of the Gaussian exponent absorbs the quadratic energy
weight. Another quarter supplies an exponential tilt. The remaining
Gaussian is integrable and factors over the labels.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L p : ℝ}

def tailMajorant (l L : ℝ) (v : Velocity) :=
  exp (2 * L + 32 / l) * exp (-(l / 4) * ‖v‖ ^ 2)

theorem tailMajorant_integrable (hl : 0 < l) (L : ℝ) : Integrable (tailMajorant l L) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Velocity)
    (by positivity : 0 < l / 4)
  exact (Integrable.of_integral_ne_zero (h.trans_ne (by positivity))).const_mul _

private theorem absorb (hl : 0 < l) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 2 ≤ exp (32 / l + (l / 8) * x) := by
  have he : 1 + x ≤ exp (16 / l + (l / 16) * x) := by
    rw [exp_add]
    calc
      _ ≤ (16 / l + 1) * ((l / 16) * x + 1) := by
        have ht : (16 / l) * ((l / 16) * x) = x := by field_simp
        linarith only [ht,show (0:ℝ) ≤ 16 / l by positivity,
          show 0 ≤ (l / 16) * x by positivity]
      _ ≤ _ := mul_le_mul (add_one_le_exp _) (add_one_le_exp _) (by positivity) (exp_pos _).le
  refine (pow_le_pow_left₀ (by positivity) he 2).trans_eq ?_
  rw [sq,← exp_add]
  congr 1
  ring

theorem PowerEnvelope.weighted_upper (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) (hp : 1 ≤ p) (hq : p ≤ powerMax l L) :
    ∀ᵐ V ∂volume, exp (l / 8 * energy V) * ((1 + energy V)^2 * powerDensity P G p V) ≤
      tensorDensity (tailMajorant l L) V := by
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  filter_upwards [hP.power_upper hG hl hL hp hq,hP.power_pos hG p] with V hv hv'
  have he : 0 ≤ energy V := (Nat.cast_nonneg _).trans (energy_ge_count V)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (absorb hl he) hv hv'.le (exp_pos _).le) (exp_pos _).le).trans ?_
  simp only [tensorDensity,tailMajorant,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← exp_nat_mul,← exp_sum,← Finset.mul_sum]
  simp only [← exp_add]
  rw [exp_le_exp,energy_eq]
  have h := mul_le_mul_of_nonneg_left hn' (show (0:ℝ) ≤ 32 / l by positivity)
  linarith only [h,show (0:ℝ) ≤ l * N by positivity]

theorem PowerEnvelope.tilted_integrable (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) (hp : 1 ≤ p) (hq : p ≤ powerMax l L) :
    Integrable (fun V => exp (l / 8 * energy V) * ((1 + energy V)^2 * powerDensity P G p V)) := by
  have hc : Continuous (fun V : Configuration N => exp (l / 8 * energy V)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_energy)
  have hd : Continuous (fun V : Configuration N => (1 + energy V)^2) :=
    (continuous_const.add continuous_energy).pow 2
  refine (tensorDensity_integrable (tailMajorant_integrable hl L)).mono'
    (hc.aestronglyMeasurable.mul (hd.aestronglyMeasurable.mul (hP.power_measurable hG p))) ?_
  filter_upwards [hP.weighted_upper hG hl hL hn hp hq,hP.power_pos hG p] with V hv hv'
  rw [Real.norm_of_nonneg (by positivity)]
  exact hv

theorem PowerEnvelope.weighted_integrable (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) (hp : 1 ≤ p) (hq : p ≤ powerMax l L) :
    Integrable (fun V => (1 + energy V)^2 * powerDensity P G p V) := by
  have hd : Continuous (fun V : Configuration N => (1 + energy V)^2) :=
    (continuous_const.add continuous_energy).pow 2
  refine (hP.tilted_integrable hG hl hL hn hp hq).mono'
    (hd.aestronglyMeasurable.mul (hP.power_measurable hG p)) ?_
  filter_upwards [hP.power_pos hG p] with V hv
  have he : 0 ≤ energy V := (Nat.cast_nonneg _).trans (energy_ge_count V)
  rw [Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity))

theorem PowerEnvelope.power_integrable (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) (hp : 1 ≤ p) (hq : p ≤ powerMax l L) :
    Integrable (powerDensity P G p) := by
  refine (hP.weighted_integrable hG hl hL hn hp hq).mono' (hP.power_measurable hG p) ?_
  filter_upwards [hP.power_pos hG p] with V hv
  have he : 0 ≤ energy V := (Nat.cast_nonneg _).trans (energy_ge_count V)
  rw [Real.norm_of_nonneg hv.le]
  exact le_mul_of_one_le_left hv.le (by nlinarith only [he,sq_nonneg (energy V)])

end FengWangKac.Sharp
