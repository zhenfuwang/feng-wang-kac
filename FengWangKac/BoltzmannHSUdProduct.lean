import FengWangKac.BoltzmannHSUdMirror

/-! # Discrete product rule and principal nonlocal damping at a spatial maximum -/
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
theorem cube_mul (x y z : Velocity) (g f : Velocity → ℝ) (v : Velocity) :
    cube x y z (fun u => g u * f u) v =
      cube x y z g v * f v +
      inc y (inc z g) (v+x) * inc x f v +
      inc x (inc z g) (v+y) * inc y f v +
      inc x (inc y g) (v+z) * inc z f v +
      inc z g (v+x+y) * inc x (inc y f) v +
      inc y g (v+x+z) * inc x (inc z f) v +
      inc x g (v+y+z) * inc y (inc z f) v +
      g (v+x+y+z) * cube x y z f v := by
  simp only [cube,inc,show v+y+x = v+x+y by abel,
    show v+z+x = v+x+z by abel,show v+z+y = v+y+z by abel,
    show v+x+z+y = v+x+y+z by abel,show v+y+z+x = v+x+y+z by abel]
  ring

def paired (γ s : ℝ) (X : Spin) (f : Velocity → ℝ) (v : Velocity) :=
  mirror γ s X f v * f (partner v X)

theorem paired_eq (γ s : ℝ) (X : Spin) (f : Velocity → ℝ) (v : Velocity) :
    paired γ s X f v = sample γ s X f v + sample γ (-s) X f v := by
  have hn : recoil (-s) X = -recoil s X := by rw [recoil,recoil,neg_div,Real.tan_neg,neg_smul]
  simp only [paired,mirror,sample,pulse,response,hn,gainFactor,neg_div,Real.cos_neg,
    partner,sub_eq_add_neg]
  ring

theorem hop (X : Spin) (f : Velocity → ℝ) (x : Velocity) :
    inc x (fun v => f (partner v X)) = fun v => inc x f (partner v X) := by
  funext v
  simp only [inc,partner,add_sub_right_comm]

theorem principal (hf : Second 8 f M) (hn : ∀ w, 0 ≤ f w) (m : Mesh x y z h)
    (hm : ∀ w, cube x y z f w ≤ cube x y z f v) (hγ : VerySoft γ) (hs : FoldAngle s)
    (X : Spin) :
    mirror γ s X (cube x y z f) v * f (partner v X) +
      (cube x y z f v - cube x y z f (v+recoil s X)) * f (partner v X) ≤
        8*M^2*h^2*s^2*(spinWeight X*tail 8 (partner v X)) := by
  have hM := hf.nonneg
  have hw := tail_pos 8 (partner v X)
  have hg := hs.gain_ge hγ
  have hd := ((le_abs_self _).trans (hs.gain_defect hγ)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.sin_nonneg (sin_le hs.1.le) 2) zero_le_two)
  have h₀ : mirror γ s X (cube x y z f) v +
      (cube x y z f v - cube x y z f (v+recoil s X)) ≤ 8*M*h^2*s^2 := by
    have hi := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cube_uniform hf m v))
      (sub_nonneg.mpr hg)).trans (mul_le_mul_of_nonneg_right hd (by positivity))
    unfold mirror
    linarith only [mul_le_mul_of_nonneg_left (hm (v+recoil s X)) (sub_nonneg.mpr hg),
      mul_le_mul_of_nonneg_left (hm (v+ -recoil s X)) (zero_le_one.trans hg),hi]
  rw [← add_mul]
  refine (mul_le_mul h₀ ((le_abs_self _).trans (hf.value _)) (hn _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (spinWeight_one X)
    (show 0 ≤ M^2*h^2*s^2*tail 8 (partner v X) by positivity)]

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
