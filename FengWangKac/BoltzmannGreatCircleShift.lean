import FengWangKac.BoltzmannGreatCirclePhase

/-! # Fourier coefficients of a translated difference -/

noncomputable section
open MeasureTheory Real Set Filter AddCircle
open scoped ENNReal InnerProductSpace Topology
namespace FengWangKac.Boltzmann
namespace Fisher.GreatCircle

local instance : Fact (0 < π) := ⟨Real.pi_pos⟩

variable {s t : ℝ} {H J : ℝ → ℝ} {g h : C(AddCircle π, ℂ)}

def shift (g : C(AddCircle π, ℂ)) (a : AddCircle π) : C(AddCircle π, ℂ) :=
  ⟨fun x => g (x+a) - g x, (g.continuous.comp (continuous_id.add continuous_const)).sub g.continuous⟩

theorem character (n : ℤ) (x a : AddCircle π) :
    fourier n a * fourier (-n) (x+a) = fourier (-n) x := by
  have hh : fourier (-n) (x+a) = fourier (-n) x * fourier (-n) a := by
    simp_rw [fourier_apply,smul_add,toCircle_add,Circle.coe_mul]
  rw [hh,mul_left_comm,← fourier_add,add_neg_cancel,fourier_zero,mul_one]

theorem shift_coeff (g : C(AddCircle π, ℂ)) (a : AddCircle π) (n : ℤ) :
    fourierCoeff (shift g a) n = (fourier n a - 1) * fourierCoeff g n := by
  let F := fun x => fourier (-n) x * g x
  have hc : Continuous F := (fourier _).continuous.mul g.continuous
  have hi : Integrable F haarAddCircle := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => F (x+a)) haarAddCircle :=
    (hc.comp (continuous_id.add (continuous_const (y := a)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : AddCircle π) :
      fourier (-n) x • shift g a x = fourier n a * F (x+a) - F x := by
    change fourier (-n) x * (g (x+a) - g x) =
      fourier n a * (fourier (-n) (x+a) * g (x+a)) - fourier (-n) x * g x
    rw [← mul_assoc,character,mul_sub]
  unfold fourierCoeff
  simp_rw [he]
  rw [integral_sub (hj.const_mul _) hi,integral_const_mul,integral_add_right_eq_self,sub_mul,one_mul]
  rfl

end Fisher.GreatCircle

end FengWangKac.Boltzmann
