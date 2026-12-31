import FengWangKac.BoltzmannHSUdCube

/-! # Paired angular shifts preserve quadratic cancellation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
theorem uniform_value (hf : Second 8 f M) (v : Velocity) : |f v| ≤ M :=
  (hf.value v).trans (mul_le_of_le_one_right hf.nonneg (tail_one _ _))

theorem pair_increment (hf : Second 8 f M) (v y : Velocity) :
    |inc y f v + inc (-y) f v| ≤ 4*M*‖y‖^2 := by
  have hM := hf.nonneg
  rcases le_or_gt ‖y‖ 1 with hy|hy
  · have he := hf.mirror hy (show ‖-y‖ ≤ 1 by simpa) (by simp) v
    rw [add_neg_cancel,norm_zero,zero_add,norm_neg,← sq] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hM (tail_one _ _)).trans (by linarith)) (sq_nonneg _))
  have hi (z) : |inc z f v| ≤ M+M :=
    (abs_sub _ _).trans (add_le_add (uniform_value hf (v+z)) (uniform_value hf v))
  exact (abs_add_le _ _).trans ((add_le_add (hi _) (hi _)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hy.le (n:=2)) hM]))

def mirror (γ s : ℝ) (X : Spin) (f : Velocity → ℝ) (v : Velocity) :=
  gainFactor γ s * (f (v+recoil s X) + f (v+ -recoil s X)) - 2*f v

theorem mirror_bound (hf : Second 8 f M) (hγ : VerySoft γ) (hs : FoldAngle s)
    (X : Spin) (v : Velocity) :
    |mirror γ s X f v| ≤ 36*M*s^2*spinWeight X := by
  have hM := hf.nonneg
  have hi := zero_le_one.trans (hs.gain_ge hγ)
  have hn := spinWeight_one X
  have hw := zero_le_one.trans hn
  have ht := pow_le_pow_left₀ hs.sin_nonneg (sin_le hs.1.le) 2
  have hj := (recoil_sq hs X).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)) hw)
  have hu := (pair_increment hf v (recoil s X)).trans
    (mul_le_mul_of_nonneg_left hj (by positivity))
  have hd := (hs.gain_defect hγ).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  have he : mirror γ s X f v =
      gainFactor γ s * (inc (recoil s X) f v + inc (-recoil s X) f v) +
      (gainFactor γ s - 1)*(2*f v) := by unfold mirror inc; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hi,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
  refine (add_le_add (mul_le_mul (hs.gain_le hγ) hu (abs_nonneg _) zero_le_two)
    (mul_le_mul hd (mul_le_mul_of_nonneg_left (uniform_value hf _) zero_le_two)
      (by positivity) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ M*s^2)]

theorem mirror_inc (γ s : ℝ) (X : Spin) (f : Velocity → ℝ) (x : Velocity) :
    inc x (mirror γ s X f) = mirror γ s X (inc x f) := by
  funext v
  unfold inc mirror
  rw [add_right_comm v x,add_right_comm v x]
  ring

theorem mirror_cube (γ s : ℝ) (X : Spin) (f : Velocity → ℝ) (x y z : Velocity) :
    cube x y z (mirror γ s X f) = mirror γ s X (cube x y z f) := by
  simp only [cube,mirror_inc]

theorem mirror_uniform (hf : ∀ v, |f v| ≤ M) (hγ : VerySoft γ) (hs : FoldAngle s)
    (X : Spin) (v : Velocity) :
    |mirror γ s X f v| ≤ 6*M := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans (hs.gain_ge hγ)),abs_mul,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
  exact (add_le_add (mul_le_mul (hs.gain_le hγ)
    ((abs_add_le _ _).trans (add_le_add (hf _) (hf _))) (abs_nonneg _) zero_le_two)
      (mul_le_mul_of_nonneg_left (hf _) zero_le_two)).trans_eq (by ring)

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
