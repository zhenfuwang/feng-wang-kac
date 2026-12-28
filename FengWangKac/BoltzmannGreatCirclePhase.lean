import Mathlib.Analysis.Fourier.AddCircle

/-! # Sharp translation multipliers for a circle of length pi -/

noncomputable section
open MeasureTheory Real Set Filter AddCircle
open scoped ENNReal InnerProductSpace Topology
namespace FengWangKac.Boltzmann
namespace Fisher.GreatCircle

local instance : Fact (0 < π) := ⟨Real.pi_pos⟩

variable {s t : ℝ} {H J : ℝ → ℝ} {g h : C(AddCircle π, ℂ)}

theorem sin_nat (n : ℕ) (s : ℝ) : |sin (n*s)| ≤ n*|sin s| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul,one_mul,sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one s)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem sin_int (n : ℤ) (s : ℝ) : |sin (n*s)| ≤ |(n:ℝ)| * |sin s| := by
  cases n with
  | ofNat n => simpa using sin_nat n s
  | negSucc n =>
    rw [Int.negSucc_eq,Int.cast_neg,neg_mul,sin_neg,abs_neg,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ ((↑n+1:ℤ):ℝ))]
    simpa using sin_nat (n+1) s

theorem exp_chord (s : ℝ) :
    ‖Complex.exp (↑(2*s) * Complex.I) - 1‖ = 2*|sin s| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  rw [mul_pow,sq_abs]
  linarith only [sin_sq_add_cos_sq (2*s),Real.cos_two_mul' s,sin_sq_add_cos_sq s]

theorem phase (n : ℤ) (s : ℝ) :
    ‖fourier n (s : AddCircle π) - 1‖ ≤ 2*|(n:ℝ)| * |sin s| := by
  rw [fourier_coe_apply,show 2*(π:ℂ)*Complex.I*n*s/π = ↑(2*((n:ℝ)*s))*Complex.I by
    push_cast
    field_simp,exp_chord]
  linarith only [sin_int n s]

end Fisher.GreatCircle

end FengWangKac.Boltzmann
