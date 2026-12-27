import FengWangKac.SharpDualGaussian
import FengWangKac.SharpDualCutoff

/-!
# Uniform estimates for every positive integer moment of the far-field envelope
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}

variable {N r : ℕ} {a l H : ℝ} {f : Velocity → ℝ}

theorem far_flux (ha : 0 < a) (N : ℕ) (v w : Velocity) :
    far N v w * exp (-a*‖w‖^2) ≤ 9 * bracket w ^ 6 * fluxEnvelope a v w := by
  have h := fluxEnvelope_nonneg a v w
  unfold far
  split
  · rcases le_total ‖v-w‖ 1 with hd|hd
    · have hs : v-w ∈ Metric.closedBall (0 : Velocity) 1 := by simpa using hd
      have he : (‖v-w‖^2)⁻¹ ≤ fluxEnvelope a v w := by
        rw [fluxEnvelope,fluxSingularity,Set.indicator_of_mem hs]
        exact le_add_of_nonneg_left (exp_pos _).le
      refine (mul_le_of_le_one_right (singular_nonneg _ _)
        (exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖]))).trans ((singular_small hd).trans ?_)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    exact mul_le_mul (singular_large hd) (gaussian_le_fluxEnvelope _ _ _)
      (exp_pos _).le (by positivity)
  rw [zero_mul]
  positivity

def farFactor (l H : ℝ) (r : ℕ) := 9^r * polynomialCost l H (6*r)

def farCost (l H : ℝ) (r : ℕ) := farFactor l H r * fluxEnvelopeMass (l/2)

theorem farCost_nonneg (hl : 0 < l) (hh : 0 < H) (hr : 0 < r) :
    0 ≤ farCost l H r := by
  have hp := polynomialCost_pos hl hh (show 0 < 6*r by positivity)
  exact mul_nonneg (mul_nonneg (by positivity) hp.le)
    (fluxEnvelopeMass_nonneg (half_pos hl))

theorem far_pointwise (hl : 0 < l) (hh : 0 < H) (hN : 0 < N) (hr : 0 < r)
    (v w : Velocity) {y : ℝ} (hy : 0 ≤ y) (he : y ≤ H * exp (-l*‖w‖^2)) :
    far N v w ^ r * y ≤ farFactor l H r * (N:ℝ)^(r-1) * fluxEnvelope (l/2) v w := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [pow_succ,Nat.succ_sub_one]
  have hp := far_nonneg N v w
  have h₁ := pow_le_pow_left₀ hp (far_bound hN v w) s
  let t := (9:ℝ)^s * (N:ℝ)^s
  let b := polynomialCost l H (6*(s+1))
  have ht : 0 ≤ t := by unfold t; positivity
  have hb : 0 ≤ b := (polynomialCost_pos hl hh (by positivity)).le
  apply le_of_mul_le_mul_right _ (pow_pos (bracket_pos w) 6)
  calc
    _ ≤ (9 * N * bracket w ^ 6)^s * far N v w * y * bracket w^6 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hp) hy) (by positivity)
    _ = (t * far N v w) * (bracket w ^ (6*(s+1)) * y) := by
      unfold t
      rw [Nat.mul_succ,pow_add]
      ring
    _ ≤ (t * far N v w) * (b * exp (-(l/2)*‖w‖^2)) :=
      mul_le_mul_of_nonneg_left (polynomial_gaussian hl hh (by positivity) w he) (by positivity)
    _ = t*b * (far N v w * exp (-(l/2)*‖w‖^2)) := by ring
    _ ≤ t*b * (9 * bracket w ^ 6 * fluxEnvelope (l/2) v w) :=
      mul_le_mul_of_nonneg_left (far_flux (half_pos hl) _ _ _) (by positivity)
    _ = _ := by unfold t b farFactor; rw [Nat.succ_eq_add_one]; ring

theorem far_moment (hl : 0 < l) (hh : 0 < H) (hN : 0 < N) (hr : 0 < r)
    (hf : GaussianProfile l H f) (v : Velocity) :
    (∫ w, far N v w ^ r ∂(hf.toPositiveDensity.law : Measure Velocity)) ≤
      farCost l H r * (N:ℝ)^(r-1) := by
  have hi := (fluxEnvelope_integrable (half_pos hl) v).const_mul
    (farFactor l H r * (N:ℝ)^(r-1))
  refine (density_comparison hf ((far_test hN v).meas.pow_const _)
    (fun w => pow_nonneg (far_nonneg _ _ _) _) hi ?_).trans_eq ?_
  · exact hf.upper.mono fun w hw => far_pointwise hl hh hN hr v w (hf.pos w).le hw
  rw [integral_const_mul,integral_fluxEnvelope (half_pos hl),farCost]
  ring

end FengWangKac.Sharp.DualFlux
