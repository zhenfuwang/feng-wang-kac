import FengWangKac.SmoothProfileCalculus
import FengWangKac.LandauDerivativeBernsteinBounds

/-!
# Gaussian bounds for the exponential of an averaged logarithm

The averaging ball has radius at most one. Quadratic upper and lower
bounds for the logarithm therefore hold with uniform constants. The
normalization constants tend to one by dominated convergence.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology ContDiff

namespace FengWangKac.SmoothProfile

variable {f : Velocity → ℝ} {l L : ℝ}

theorem average_bounds (hf : Continuous f) (n : ℕ) (v : Velocity) {a b : ℝ}
    (h : ∀ y : Velocity, ‖y‖ ≤ 1 → f (v - radius n • y) ∈ Icc a b) :
    average n f v ∈ Icc a b := by
  have hm (c : ℝ) : (∫ y, kernel y * c) = c := by rw [integral_mul_const,mass,one_mul]
  have hi := average_integrable hf n v
  constructor
  · refine (hm a).symm.trans_le (integral_mono (integrable.mul_const a) hi fun y => ?_)
    by_cases hy : kernel y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (h y (support y (subset_tsupport _ hy))).1 (nonneg _)
  · refine (integral_mono hi (integrable.mul_const b) fun y => ?_).trans_eq (hm b)
    by_cases hy : kernel y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (h y (support y (subset_tsupport _ hy))).2 (nonneg _)

private theorem square_le {x z : Velocity} (h : ‖x-z‖ ≤ 1) :
    ‖x‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 := by
  have hx : ‖x‖ ≤ 1 + ‖z‖ :=
    (by simpa using norm_add_le (x-z) z : ‖x‖ ≤ ‖x-z‖ + ‖z‖).trans (add_le_add_right h _)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2,sq_nonneg (‖z‖ - 1)]

def raw (f : Velocity → ℝ) (n : ℕ) (v : Velocity) := exp (average n (logDensity f) v)

theorem raw_pos (f : Velocity → ℝ) (n : ℕ) (v : Velocity) : 0 < raw f n v := exp_pos _

theorem raw_smooth (h : GaussianProfile l L f) (hc : Continuous f) (n : ℕ) :
    ContDiff ℝ ∞ (raw f n) :=
  (average_smooth (hc.log fun v => (h.pos v).ne') n).exp

theorem raw_bounds (hl : 0 < l) (hL : 0 < L) (h : GaussianProfile l L f)
    (hc : Continuous f) (n : ℕ) (v : Velocity) :
    l * exp (-2*L) * exp (-(2*L) * ‖v‖ ^ 2) ≤ raw f n v ∧
    raw f n v ≤ L * exp l * exp (-(l/2) * ‖v‖ ^ 2) := by
  have hh (y : Velocity) (hy : ‖y‖ ≤ 1) :
      logDensity f (v - radius n • y) ∈
        Icc (log l + -2*L + -(2*L) * ‖v‖ ^ 2) (log L + l + -(l/2) * ‖v‖ ^ 2) := by
    let z := v - radius n • y
    obtain ⟨h₁,h₂⟩ := h.pointwise_bounds hc z
    have hx : ‖z-v‖ ≤ 1 := (shift_le n v y hy).trans (radius_le n)
    have hx' : ‖v-z‖ ≤ 1 := by rwa [norm_sub_rev]
    have hb := Real.log_le_log (by positivity) h₁
    have ha := Real.log_le_log (h.pos z) h₂
    rw [Real.log_mul hl.ne' (exp_pos _).ne',log_exp] at hb
    rw [Real.log_mul hL.ne' (exp_pos _).ne',log_exp] at ha
    change log (f z) ∈ _
    exact ⟨by linarith only [hb,mul_le_mul_of_nonneg_left (square_le hx) hL.le],
      by linarith only [ha,mul_le_mul_of_nonneg_left (square_le hx') hl.le]⟩
  have hd := average_bounds (f := logDensity f) (hc.log fun x => (h.pos x).ne') n v hh
  have he := And.intro (exp_le_exp.mpr hd.1) (exp_le_exp.mpr hd.2)
  simpa only [exp_add,exp_log hl,exp_log hL,raw] using he

theorem raw_limit (h : GaussianProfile l L f) (hc : Continuous f) (v : Velocity) :
    Tendsto (fun n => raw f n v) atTop (𝓝 (f v)) := by
  have hh : Continuous (logDensity f) := hc.log fun z => (h.pos z).ne'
  simpa only [raw,logDensity,exp_log (h.pos v)] using (average_limit hh v).rexp

def normalizer (f : Velocity → ℝ) (n : ℕ) := ∫ v, raw f n v

theorem normalizer_limit (hl : 0 < l) (hL : 0 < L) (h : GaussianProfile l L f)
    (hc : Continuous f) : Tendsto (normalizer f) atTop (𝓝 1) := by
  rw [← h.mass]
  refine tendsto_integral_of_dominated_convergence
    (fun v : Velocity => L * exp l * exp (-(l/2) * ‖v‖ ^ 2))
    (fun n => (raw_smooth h hc n).continuous.aestronglyMeasurable)
    ((gaussian_integrable_velocity (half_pos hl)).const_mul _) ?_
    (ae_of_all _ (raw_limit h hc))
  intro n
  exact ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (raw_pos f n v).le]
    exact (raw_bounds hl hL h hc n v).2

end FengWangKac.SmoothProfile
