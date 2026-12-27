import FengWangKac.BoltzmannEnergyGibbs

/-! # The positive part of the logarithmic jump is integrable -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal

theorem Jump.log_meas {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (J : Jump μ) {u v : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    AEMeasurable (J.logFlux u v) J.law := by
  have h := (hu.aemeasurable.div hv.aemeasurable).aestronglyMeasurable
  exact (J.source_meas hu.1).aemeasurable.mul
    ((J.target_meas h).aemeasurable.div (J.source_meas h).aemeasurable).log

theorem logJump_upper {x y r d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 < r) (hd : 0 ≤ d) (h : -log r ≤ d) :
    max 0 (logJump x y r) ≤ y + x*d := by
  have hn := add_nonneg hy (mul_nonneg hx hd)
  refine max_le hn ?_
  rcases hx.eq_or_lt with hx|hx
  · simpa [logJump,← hx] using hy
  rcases hy.eq_or_lt with hy|hy
  · simpa [logJump,← hy] using mul_nonneg hx.le hd
  rw [logJump,Real.log_div (div_pos hy hx).ne' hr.ne']
  have ht := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have hm := mul_le_mul_of_nonneg_left (show log (y/x) - log r ≤ y/x + d by linarith) hx.le
  rw [mul_add,mul_div_cancel₀ _ hx.ne'] at hm
  exact hm

def logAmplitude (c C : ℝ) := |log (C^2) - log (c^2)|

theorem TwoGaussians.negative_log_gain (h : TwoGaussians f c C a A)
    (hf : PositiveDensity f) (x : Event) :
    -log (gainRatio f x) ≤ logAmplitude c C + A * energy (before x) := by
  have h1 := Real.log_le_log (product_pos hf _) (h.pair_upper (before x))
  have h2 := Real.log_le_log (mul_pos (pow_pos h.lower_pos 2) (exp_pos _))
    (h.pair_lower (after x))
  rw [pairBell,Real.log_mul (pow_pos h.upper_pos 2).ne' (exp_pos _).ne',Real.log_exp] at h1
  rw [Real.log_mul (pow_pos h.lower_pos 2).ne' (exp_pos _).ne',Real.log_exp,
    after,energy_outgoing] at h2
  rw [gainRatio,Real.log_div (product_pos hf _).ne' (product_pos hf _).ne',logAmplitude]
  have he : 0 ≤ energy (before x) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold after before at *
  linarith only [h1,h2,mul_nonneg h.decay.le he,le_abs_self (log (C^2) - log (c^2))]

theorem TwoGaussians.positive_log_integrable (h : TwoGaussians f c C a A)
    (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f))
    (hb : W.pair.Bounded L) (hi : i ≠ l) :
    Integrable (fun z => max 0 ((W.particle hi).logFlux F (tensorDensity f) z))
      (W.particle hi).law := by
  let J := W.particle hi
  have hu := hF.integrable_left
  have hm := J.log_meas hu (tensorDensity_integrable hf.integrable)
  have hj := W.bounded_particle hi hb
  have hE := (hu.mul_const (logAmplitude c C)).add''
    ((h.kinetic_integrable hf hF).mul_const (2*A))
  refine ((hj.target hu).add'' (hj.source hE)).mono'
    (aemeasurable_const.max hm).aestronglyMeasurable ?_
  filter_upwards [J.ae_first hF.nonneg,J.ae_target hF.nonneg] with z hx hy
  rw [Real.norm_of_nonneg (le_max_left _ _),logFlux_eq W hf hi]
  have hd : 0 ≤ logAmplitude c C + A * (2 * totalKinetic z.1) :=
    add_nonneg (abs_nonneg _) (mul_nonneg h.exponent.le (by
      exact mul_nonneg (by norm_num) (totalKinetic_nonneg _)))
  refine (logJump_upper hx hy (gainRatio_pos hf (event i l z)) hd
    ((h.negative_log_gain hf _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pair_kinetic z.1 i l) h.exponent.le)))).trans_eq ?_
  dsimp [J]
  ring

end FengWangKac.Boltzmann
