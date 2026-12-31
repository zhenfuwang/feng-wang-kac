import FengWangKac.BoltzmannHSUdRadial

/-! # A compactly supported averaging kernel and its translation estimate -/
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
def tent (u : Velocity) := max (1-‖u‖) 0

@[fun_prop] theorem tent_cont : Continuous tent := by unfold tent; fun_prop

theorem tent_nonneg (u : Velocity) : 0 ≤ tent u := le_max_right _ _

theorem tent_le (u : Velocity) : tent u ≤ 1 :=
  max_le (sub_le_self _ (norm_nonneg _)) zero_le_one

theorem tent_zero (h : 1 ≤ ‖w‖) : tent w = 0 := max_eq_right (by linarith)

theorem tent_product (hf : Continuous f) (x : Velocity) :
    Integrable (fun w => tent (w-x) * f w) := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x 1)
  intro w hw
  rw [mem_closedBall,dist_eq_norm]
  by_contra! h
  exact hw (show tent (w-x)*f w = 0 by rw [tent_zero h.le,zero_mul])

theorem tent_int : Integrable tent := by
  simpa only [sub_zero,mul_one] using tent_product (continuous_const (y := (1:ℝ))) 0

def mass := ∫ w, tent w

theorem mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_nonzero (x := (0:Velocity)) tent_cont tent_int tent_nonneg
    (by simp [tent])

theorem tent_lip (x w : Velocity) : |tent (w-x) - tent w| ≤ ‖x‖ := by
  have ht := abs_norm_sub_norm_le (w-x) w
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,abs_le] at ht
  unfold tent
  rw [abs_le]
  have hn := norm_nonneg x
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem tent_increment (hx : ‖x‖ ≤ 1) (w : Velocity) :
    |tent (w-x) - tent w| ≤ 4096*‖x‖*tail 8 w := by
  have ht : 1 ≤ 4096*tail 8 w ∨ (tent (w-x) = 0 ∧ tent w = 0) := by
    by_cases h : ‖w‖ ≤ 1
    · have hu := scaled_ball (R := 1) zero_lt_one h
      rw [inv_one,one_smul] at hu
      left; linarith
    by_cases h' : ‖w-x‖ ≤ 1
    · have hu := scaled_ball (R := 1) zero_lt_one h'
      rw [inv_one,one_smul,sub_eq_add_neg] at hu
      have hi := tail_local 8 (show ‖-x‖ ≤ 1 by simpa) w
      left; linarith
    exact Or.inr ⟨tent_zero (le_of_not_ge h'),tent_zero (le_of_not_ge h)⟩
  rcases ht with ht|⟨ht,hu⟩
  · exact (tent_lip _ _).trans (by linarith only [mul_le_mul_of_nonneg_left ht (norm_nonneg x)])
  rw [ht,hu,sub_zero,abs_zero]
  have := tail_pos 8 w
  positivity

theorem tent_difference (hx : ‖x‖ ≤ 1) (hf : Continuous f) (hu : ∀ v, |f v| ≤ M) :
    (∫ w, tent w * (f (w+x) - f w)) ≤ 4096*‖x‖*M*polynomialMass := by
  have hm := (abs_nonneg _).trans (hu 0)
  have h₁ : Integrable (fun w => tent w * f (w+x)) := by
    simpa only [sub_zero] using tent_product (hf.comp (continuous_id'.add continuous_const)) 0
  have h₂ : Integrable (fun w => tent w * f w) := by
    simpa only [sub_zero] using tent_product hf 0
  have he : (∫ w, tent w * f (w+x)) = ∫ w, tent (w-x) * f w := by
    rw [← integral_add_right_eq_self (fun w => tent (w-x)*f w) x]
    simp only [add_sub_cancel_right]
  simp_rw [mul_sub]
  rw [integral_sub h₁ h₂,he,← integral_sub (tent_product hf x) h₂,polynomialMass,
    ← integral_const_mul]
  refine integral_mono ((tent_product hf x).sub h₂)
    ((tail_int (by decide : 4 ≤ 8)).const_mul _) (fun w => ?_)
  change tent (w-x)*f w - tent w*f w ≤ _
  rw [← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul (tent_increment hx w) (hu w) (abs_nonneg _)
    ((abs_nonneg _).trans (tent_increment hx w))).trans_eq (by ring)

def defect (g : Velocity → ℝ) (v : Velocity) (r : ℝ) (w : Velocity) :=
  tent w * (g v - g (v+r • w))

theorem defect_int (hg : Continuous g) (v : Velocity) (r : ℝ) :
    Integrable (defect g v r) := by
  have hi : Continuous (fun w : Velocity => g v - g (v+r • w)) := by fun_prop
  simpa only [defect,sub_zero] using tent_product hi 0

theorem tent_average (hf : Second 8 f M) (m : Mesh x y z h) (hr : h ≤ r)
    (v : Velocity) :
    mass*cube x y z f v - 4096*(h/r)*(M*h^2)*polynomialMass ≤
      ∫ w, defect (cube x y z f) v r w := by
  have hM := hf.nonneg
  have hr₀ := m.scale.1.trans_le hr
  let g (w : Velocity) := inc y (inc z f) (v+r • w)
  have hg : Continuous g := by have hu := hf.continuous; unfold g inc; fun_prop
  have hh : ‖r⁻¹ • x‖ ≤ h/r := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr₀).le,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left m.first (inv_pos.mpr hr₀).le
  have he (w) : cube x y z f (v+r • w) = g (w+r⁻¹ • x) - g w := by
    unfold g
    rw [smul_add,smul_inv_smul₀ hr₀.ne',← add_assoc]
    rfl
  have hI : Integrable (fun w => tent w * cube x y z f (v+r • w)) := by
    have hu : Continuous (fun w : Velocity => cube x y z f (v+r • w)) :=
      (cube_cont hf.continuous _ _ _).comp (by fun_prop)
    simpa only [sub_zero] using tent_product hu 0
  simp only [defect,mul_sub]
  rw [integral_sub (tent_int.mul_const _) hI,integral_mul_const,mass]
  apply sub_le_sub_left
  simp_rw [he]
  refine (tent_difference (hh.trans ((div_le_one hr₀).mpr hr)) hg (M := M*h^2)
    (fun w => (double hf m.scale.2 m.second m.third _).trans
      (mul_le_of_le_one_right (by positivity) (tail_one _ _)))).trans ?_
  have hi := polynomialMass_nonneg
  gcongr

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
