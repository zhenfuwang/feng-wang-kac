import FengWangKac.BoltzmannHSUcProfile

/-! # An integrated bound for exponentially small tails of mixed differences -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay

def volumeCost (C a : ℝ) := C * polynomialPrice (a/2) 8

def polynomialMass := ∫ v, tail 8 v

theorem polynomialMass_nonneg : 0 ≤ polynomialMass :=
  integral_nonneg fun v => (tail_pos 8 v).le

theorem scaled_mass (hR : 0 < R) :
    Expected volume (fun z : Velocity => tail 8 (R⁻¹ • z)) (R^3 * polynomialMass) := by
  refine ⟨(tail_int (by decide : 4 ≤ 8)).comp_smul (inv_ne_zero hR.ne'),?_⟩
  rw [Measure.integral_comp_smul_of_nonneg volume (tail 8) _ (hR := (inv_pos.mpr hR).le),
    smul_eq_mul,polynomialMass]
  simp only [Velocity,finrank_euclideanSpace_fin,inv_pow,inv_inv,le_refl]

theorem scaled_ball (hR : 0 < R) (hv : ‖v‖ ≤ R) :
    1 ≤ 16 * tail 8 (R⁻¹ • v) := by
  rw [tail,← div_eq_mul_inv,one_le_div (pow_pos (bracket_pos _) _)]
  have hv' : ‖R⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hR).le,inv_mul_le_iff₀ hR,mul_one]
    exact hv
  have hb : bracket (R⁻¹ • v)^2 ≤ 2 := by
    rw [bracket_sq]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hv' 2]
  rw [show 8 = 2 * 4 by norm_num,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hb 4).trans_eq (by norm_num)

theorem gaussian_far (hR : 0 < R) (hv : R ≤ ‖v‖) (hc : 0 ≤ C) (ha : 0 < a) :
    bell C a v ≤ volumeCost C a * exp (-(a/2)*R^2) * tail 8 v := by
  have he : exp (-a * ‖v‖^2) ≤ exp (-(a/2)*R^2) * exp (-(a/2)*‖v‖^2) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hv 2) ha.le]
  refine (mul_le_mul_of_nonneg_left he hc).trans ?_
  have hp := polynomial_bound (half_pos ha) 8 v
  unfold volumeCost
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ C*exp (-(a/2)*R^2) by positivity)]

theorem volume_control (hf : Measurable f) (hC : 0 ≤ C) (ha : 0 < a)
    (hM : ∀ v, |f v| ≤ M) (hG : ∀ v, |f v| ≤ bell C a v) (hR : 0 < R) :
    Expected volume (fun w => |f w|) ((16*M * R^3 + volumeCost C a * exp (-(a/2)*R^2)) *
      polynomialMass) := by
  have hm := (abs_nonneg _).trans (hM 0)
  have hv : 0 ≤ volumeCost C a := mul_nonneg hC (polynomialPrice_pos (half_pos ha) 8).le
  have hi : Expected volume (tail 8) polynomialMass := ⟨tail_int (by decide),le_rfl⟩
  rw [add_mul,mul_assoc (16*M)]
  refine (((scaled_mass hR).scale (by positivity : 0 ≤ 16*M)).add
    (hi.scale (by positivity : 0 ≤ volumeCost C a * exp (-(a/2)*R^2)))).mono
      hf.abs (fun _ => abs_nonneg _) (fun w => ?_)
  have hp := tail_pos 8 w
  have ht := tail_pos 8 (R⁻¹ • w)
  rcases le_total ‖w‖ R with hw|hw
  · refine le_add_of_le_of_nonneg ((hM w).trans ?_) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (scaled_ball hR hw) hm]
  exact le_add_of_nonneg_of_le (by positivity) ((hG w).trans (gaussian_far hR hw hC ha))

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
