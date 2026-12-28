import FengWangKac.BoltzmannGreatCircleShift

/-! # Differentiation of the periodic profile in Fourier coordinates -/

noncomputable section
open MeasureTheory Real Set Filter AddCircle
open scoped ENNReal InnerProductSpace Topology
namespace FengWangKac.Boltzmann
namespace Fisher.GreatCircle

local instance : Fact (0 < π) := ⟨Real.pi_pos⟩

variable {s t : ℝ} {H J : ℝ → ℝ} {g h : C(AddCircle π, ℂ)}

def Derivative (g h : C(AddCircle π, ℂ)) :=
  ∀ t : ℝ, HasDerivAt (fun r : ℝ => g r) (h t) t

set_option maxHeartbeats 500000 in
theorem Derivative.coeff (hd : Derivative g h) (n : ℤ) :
    fourierCoeff h n = (2*Complex.I*n) * fourierCoeff g n := by
  let c : ℂ := -2 * π * Complex.I * n / π
  have hc : c = -(2*Complex.I*n) := by
    unfold c
    field_simp
  have hm := AddCircle.continuous_mk' π
  have h₁ : Continuous (fun x : ℝ => c * fourier (-n) (x : AddCircle π)) :=
    continuous_const.mul ((fourier _).continuous.comp hm)
  have h₂ : Continuous (fun x : ℝ => h x) := h.continuous.comp hm
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_fourier_neg π n x) (fun x _ => hd x)
    (h₁.intervalIntegrable 0 π) (h₂.intervalIntegrable 0 π)
  change (∫ x in (0:ℝ)..π, fourier (-n) (x : AddCircle π) * h x) =
    fourier (-n) (π : AddCircle π) * g π - fourier (-n) ((0:ℝ) : AddCircle π) * g (0:ℝ) -
      ∫ x in (0:ℝ)..π, c * fourier (-n) (x : AddCircle π) * g x at hi
  rw [AddCircle.coe_period,AddCircle.coe_zero,sub_self,zero_sub] at hi
  simp_rw [mul_assoc c] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  rw [fourierCoeff_eq_intervalIntegral h n 0,fourierCoeff_eq_intervalIntegral g n 0,zero_add]
  simp only [smul_eq_mul,Complex.real_smul,hi,hc]
  ring

theorem Derivative.multiplier (hd : Derivative g h) (n : ℤ) (s : ℝ) :
    ‖fourierCoeff (shift g s) n‖^2 ≤ sin s^2 * ‖fourierCoeff h n‖^2 := by
  rw [shift_coeff,hd.coeff,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_ofNat,Complex.norm_intCast]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (phase n s) (norm_nonneg _)) 2).trans_eq ?_
  simp only [mul_pow,sq_abs]
  ring

end Fisher.GreatCircle

end FengWangKac.Boltzmann
