import FengWangKac.BoltzmannHSUcClassical
import FengWangKac.BoltzmannContinuationBand

/-! # Third spatial differences and a Gaussian estimate at their base point -/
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
def cube (x y z : Velocity) (f : Velocity → ℝ) := inc x (inc y (inc z f))

theorem cube_cont (hf : Continuous f) (x y z : Velocity) :
    Continuous (cube x y z f) := by
  unfold cube inc
  fun_prop

structure Mesh (x y z : Velocity) (h : ℝ) : Prop where
  scale : h ∈ Ioc 0 1
  first : ‖x‖ ≤ h
  second : ‖y‖ ≤ h
  third : ‖z‖ ≤ h

theorem Mesh.flip (m : Mesh x y z h) : Mesh (-x) y z h :=
  ⟨m.scale,by rw [norm_neg]; exact m.first,m.second,m.third⟩

theorem cube_neg (x y z : Velocity) (f : Velocity → ℝ) (v : Velocity) :
    cube (-x) y z f (v+x) = - cube x y z f v := by
  unfold cube
  simp only [inc,add_neg_cancel_right,neg_sub]

theorem single (hf : Second 8 f M) (hh : h ≤ 1) (hx : ‖x‖ ≤ h) (v : Velocity) :
    |inc x f v| ≤ M*h*tail 8 v := by
  have hM := hf.nonneg
  have ht := tail_pos 8 v
  exact (hf.first (hx.trans hh) v).trans
    ((mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ M*tail 8 v)).trans_eq (by ring))

theorem double (hf : Second 8 f M) (hh : h ≤ 1)
    (hx : ‖x‖ ≤ h) (hy : ‖y‖ ≤ h) (v : Velocity) :
    |inc x (inc y f) v| ≤ M*h^2*tail 8 v := by
  have hM := hf.nonneg
  have ht := tail_pos 8 v
  have hh' := (norm_nonneg _).trans hy
  exact (hf.second (hy.trans hh) (hx.trans hh) v).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ M*tail 8 v)) hx
      (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem cube_bound (hf : Second 8 f M) (m : Mesh x y z h) (v : Velocity) :
    |cube x y z f v| ≤ 257*M*h^2*tail 8 v := by
  have hi := double hf m.scale.2 m.second m.third
  have hM := hf.nonneg
  exact (abs_sub _ _).trans ((add_le_add
    ((hi (v+x)).trans (mul_le_mul_of_nonneg_left
      (tail_local 8 (m.first.trans m.scale.2) v) (by positivity))) (hi v)).trans_eq (by ring))

theorem cube_uniform (hf : Second 8 f M) (m : Mesh x y z h) (v : Velocity) :
    |cube x y z f v| ≤ 2*M*h^2 := by
  have hM := hf.nonneg
  have hi (w) := (double hf m.scale.2 m.second m.third w).trans
    (mul_le_of_le_one_right (by positivity) (tail_one _ _))
  exact (abs_sub _ _).trans ((add_le_add (hi (v+x)) (hi v)).trans_eq (by ring))

theorem double_gaussian (hf : LogSlice f c C a A L) (hh : h ∈ Ioc 0 1)
    (hx : ‖x‖ ≤ h) (hy : ‖y‖ ≤ h) (v : Velocity) :
    |inc x (inc y f) v| ≤ bell (mixedCost C a L) (a/8) v * h^2 := by
  have hi {x : Velocity} (hx : ‖x‖ ≤ h) : ‖h⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh.1).le,inv_mul_le_iff₀ hh.1,mul_one]
    exact hx
  have hu := mixed_gaussian hf (hi hx) (hi hy) hh hh v
  change |inc x (inc y f) v| ≤ _
  unfold mixed diff at hu
  rw [smul_inv_smul₀ hh.1.ne',smul_inv_smul₀ hh.1.ne',← sub_div,abs_div,abs_div,
    abs_of_pos hh.1,div_le_iff₀ hh.1,div_le_iff₀ hh.1,mul_assoc,← sq] at hu
  exact hu

def gauss (C a L : ℝ) := 2*mixedCost C a L * exp (a/8)

theorem cube_gaussian (hf : LogSlice f c C a A L) (m : Mesh x y z h) (v : Velocity) :
    |cube x y z f v| ≤ bell (gauss C a L) (a/16) v * h^2 := by
  have hm : 0 ≤ mixedCost C a L :=
    mul_nonneg (gradientCost_nonneg hf.bounds.upper_pos hf.bounds.decay hf.logControl.nonneg)
      (exp_pos _).le
  have ha := hf.bounds.decay
  have hu {w} (hw : ‖w‖ ≤ 1) := (double_gaussian hf m.scale m.second m.third (v+w)).trans
    (mul_le_mul_of_nonneg_right (bell_near hm (by positivity : 0 < a/8) hw v) (sq_nonneg h))
  have hv := hu (show ‖(0:Velocity)‖ ≤ 1 by simp)
  rw [add_zero] at hv
  exact (abs_sub _ _).trans ((add_le_add (hu (m.first.trans m.scale.2)) hv).trans_eq
    (by rw [show a/8/2 = a/16 by ring]; unfold bell gauss; ring))

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
