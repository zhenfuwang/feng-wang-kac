import FengWangKac.BoltzmannHSEaaDyadic

/-! # A telescoping comparison with the regularized Riesz potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}

open Clipped

def profile (α r : ℝ) (v : Velocity) := (max r ‖v‖)^(-α)

theorem profile_nonneg (α r : ℝ) (v : Velocity) : 0 ≤ profile α r v :=
  Real.rpow_nonneg ((norm_nonneg v).trans (le_max_right _ _)) _

theorem profile_anti (hα : 0 < α) (hr : 0 < r) (hs : r ≤ s) (v : Velocity) :
    profile α s v ≤ profile α r v :=
  Real.rpow_le_rpow_of_nonpos (hr.trans_le (le_max_left _ _)) (max_le_max hs le_rfl) (neg_nonpos.mpr hα.le)

theorem profile_ceiling (hα : 0 < α) (hr : 0 < r) (v : Velocity) :
    profile α r v ≤ r^(-α) :=
  Real.rpow_le_rpow_of_nonpos hr (le_max_left _ _) (neg_nonpos.mpr hα.le)

theorem comparison (hα : 0 < α) (hr : 0 < r) (v : Velocity) :
    inverse (α/2) r v ≤ profile α r v ∧
      profile α r v ≤ (2:ℝ)^(α/2)*inverse (α/2) r v := by
  have hp : 0 < max r ‖v‖ := hr.trans_le (le_max_left _ _)
  have h₁ : (max r ‖v‖)^2 ≤ Clipped.radius r v := by
    unfold Clipped.radius
    rcases le_total r ‖v‖ with h | h
    · rw [max_eq_right h]
      nlinarith
    rw [max_eq_left h]
    nlinarith
  have h₂ : Clipped.radius r v ≤ 2*(max r ‖v‖)^2 := by
    unfold Clipped.radius
    linarith only [pow_le_pow_left₀ hr.le (le_max_left r ‖v‖) 2,
      pow_le_pow_left₀ (norm_nonneg v) (le_max_right r ‖v‖) 2]
  have he : profile α r v = ((max r ‖v‖)^2)^(-(α/2)) := by
    rw [profile,← Real.rpow_natCast_mul hp.le]
    push_cast
    congr 1
    ring
  rw [he]
  refine ⟨Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by linarith),?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (radius_pos hr _) h₂ (by linarith : -(α/2) ≤ 0)) (by positivity : (0:ℝ) ≤ 2^(α/2)))
  rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2), add_neg_cancel,Real.rpow_zero,one_mul]

theorem lower_step (hg : ∀ v, 0 ≤ g v) (hα : 0 < α) (hr : 0 < r) (x v : Velocity) :
    (1-(2:ℝ)^(-α)) * (r^(-α)*(closedBall x r).indicator g v) ≤
      g v * (profile α r (v-x)-profile α (2*r) (v-x)) := by
  by_cases hv : v ∈ closedBall x r
  · rw [indicator_of_mem hv]
    rw [mem_closedBall,dist_eq_norm] at hv
    rw [profile,profile,max_eq_left hv,max_eq_left (show ‖v-x‖ ≤ 2*r by linarith),
      Real.mul_rpow (by norm_num) hr.le]
    exact le_of_eq (by ring)
  rw [indicator_of_notMem hv,mul_zero,mul_zero]
  exact mul_nonneg (hg _) (sub_nonneg.mpr (profile_anti hα hr (by linarith) _))

theorem upper_step (hg : ∀ v, 0 ≤ g v) (hα : 0 < α) (hr : 0 < r) (x v : Velocity) :
    g v * (profile α (r/2) (v-x)-profile α r (v-x)) ≤
      (2:ℝ)^α * (r^(-α)*(closedBall x r).indicator g v) := by
  by_cases hv : v ∈ closedBall x r
  · rw [indicator_of_mem hv]
    refine (mul_le_mul_of_nonneg_left ((sub_le_self _ (profile_nonneg _ _ _)).trans
      (profile_ceiling hα (half_pos hr) _)) (hg _)).trans_eq ?_
    rw [Real.div_rpow hr.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
    ring
  rw [indicator_of_notMem hv]
  rw [mem_closedBall,dist_eq_norm] at hv
  rw [profile,profile,max_eq_right (show r/2 ≤ ‖v-x‖ by linarith),
    max_eq_right (le_of_not_ge hv),sub_self,mul_zero,mul_zero,mul_zero]

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
