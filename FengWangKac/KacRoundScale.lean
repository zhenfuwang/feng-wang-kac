import FengWangKac.KacTestRegularity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth radial kernels on particle configurations

The configuration norm is the maximum of the particle speeds. Instead of
applying a bump directly to that norm, we use the sum of squared speeds.
This makes the kernel smooth and radial for the full Euclidean geometry.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace FengWangKac.KacRound

variable {N : ℕ} {a : ℝ}

/-- A scalar cutoff of the squared radius, constant on the inner half. -/
def profile : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def scaled (c a : ℝ) (V : Configuration N) := c * profile (a ^ 2 * (energy V - N))

theorem scaled_smooth (c a : ℝ) : ContDiff ℝ ∞ (scaled (N := N) c a) :=
  contDiff_const.mul (profile.contDiff.comp
    (contDiff_const.mul (contDiff_energy.sub contDiff_const)))

theorem scaled_energy (c a : ℝ) {V : Configuration N} (hv : V ∈ tsupport (scaled c a)) :
    a ^ 2 * (energy V - N) ≤ 1 := by
  have hc : Continuous (fun V : Configuration N => a ^ 2 * (energy V - N)) :=
    continuous_const.mul (contDiff_energy.continuous.sub continuous_const)
  refine closure_minimal ?_ (isClosed_le hc continuous_const) hv
  intro W hw
  by_contra! hn
  have h : 1 ≤ a ^ 2 * (energy W - N) := le_of_not_ge hn
  have hz : profile (a ^ 2 * (energy W - N)) = 0 :=
    profile.zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs]; exact h.trans (le_abs_self _))
  exact hw (by rw [scaled,hz,mul_zero])

theorem scaled_tsupport (c : ℝ) (ha : 0 < a) :
    tsupport (scaled (N := N) c a) ⊆ closedBall 0 (1 / a) := by
  intro V hv
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 / a)).mpr
  intro i
  rw [le_div_iff₀' ha]
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,one_pow]
  refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)).trans (scaled_energy c a hv)
  rw [energy_eq,add_sub_cancel_left]
  exact Finset.single_le_sum (f := fun j => ‖V j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem scaled_compact (c : ℝ) (ha : 0 < a) : HasCompactSupport (scaled (N := N) c a) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (scaled_tsupport c ha)

def mass (N : ℕ) := ∫ V : Configuration N, scaled 1 1 V

theorem mass_pos (N : ℕ) : 0 < mass N := by
  apply (scaled_smooth 1 1).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (scaled_compact 1 zero_lt_one) (fun V => mul_nonneg zero_le_one profile.nonneg)
    (x := (0 : Configuration N))
  have he : energy (0 : Configuration N) = (N : ℝ) := by simp [energy_eq]
  rw [scaled,he,sub_self,mul_zero,profile.one_of_mem_closedBall
    (mem_closedBall_self profile.rIn_pos.le),one_mul]
  exact one_ne_zero

def gain (N : ℕ) (a : ℝ) := a ^ Module.finrank ℝ (Configuration N) / mass N

theorem gain_pos (N : ℕ) (ha : 0 < a) : 0 < gain N a :=
  div_pos (pow_pos ha _) (mass_pos N)

def kernel (a : ℝ) : Configuration N → ℝ := scaled (gain N a) a

theorem kernel_nonneg (ha : 0 < a) (V : Configuration N) : 0 ≤ kernel a V :=
  mul_nonneg (gain_pos N ha).le profile.nonneg

theorem kernel_le (ha : 0 < a) (V : Configuration N) : kernel a V ≤ gain N a :=
  mul_le_of_le_one_right (gain_pos N ha).le profile.le_one

theorem kernel_neg (a : ℝ) (V : Configuration N) : kernel a (-V) = kernel a V := by
  simp [kernel,scaled,energy_eq]

theorem kernel_integral (ha : 0 < a) : (∫ V : Configuration N, kernel a V) = 1 := by
  have hscale (V : Configuration N) : kernel a V = gain N a * scaled 1 1 (a • V) := by
    simp only [kernel,scaled,energy_eq,Pi.smul_apply,add_sub_cancel_left,one_pow,one_mul,
      norm_smul,mul_pow,Real.norm_of_nonneg ha.le,Finset.mul_sum]
  simp_rw [hscale]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg _ _ _ (hR := ha.le),smul_eq_mul]
  change gain N a * ((a ^ Module.finrank ℝ (Configuration N))⁻¹ * mass N) = 1
  have hm := mass_pos N
  unfold gain
  field_simp

end FengWangKac.KacRound
