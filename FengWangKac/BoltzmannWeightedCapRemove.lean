import FengWangKac.BoltzmannWeightedCapClipped

/-! # Removal of the clipping scale with uniform velocity weights -/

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
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

def potential (g : Velocity → ℝ) (x : Velocity) (α : ℝ) (v : Velocity) :=
  bracket v^j₀ * g v * ‖v-x‖^(-α)

theorem potential_meas (hg : Measurable g) (x : Velocity) (α : ℝ) :
    Measurable (potential j₀ g x α) := by
  have hb : Measurable bracket := by unfold bracket; fun_prop
  exact ((hb.pow_const j₀).mul hg).mul (((measurable_id.sub measurable_const).norm).pow_const (-α))

theorem potential_nn (hg : ∀ v, 0 ≤ g v) (x : Velocity) (α : ℝ) (v : Velocity) :
    0 ≤ potential j₀ g x α v :=
  mul_nonneg (mul_nonneg (pow_nonneg (bracket_pos v).le _) (hg v))
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem recover (hn : j₀ ≤ n) (hg : ∀ v, 0 ≤ g v) (hm : Measurable g)
    (h : Expected volume (Relaxation.weight n g) B)
    (hf : ∀ v, 0 ≤ f v) (hi : Integrable f) (hx : ∀ v ∈ closedBall x 1, f v = g v)
    (hα : 0 < α) (hs : 0 < s)
    (hc : ∀ i, bracket x^j₀ * total f x α (scale s i) ≤ R) :
    Expected volume (potential j₀ g x α) (2^j₀*R+B) := by
  have hp := bracket_pos x
  have hl := remove_scale hf hi hα hs fun i =>
    (le_div_iff₀ (pow_pos hp j₀)).mpr (by rw [mul_comm]; exact hc i)
  have hr := (hl.scale (show 0 ≤ 2^j₀ * bracket x^j₀ by positivity)).add h
  rw [show 2^j₀*bracket x^j₀*(R/bracket x^j₀) = 2^j₀*R by field_simp] at hr
  refine hr.mono (potential_meas j₀ hm _ _) (potential_nn j₀ hg _ _) ?_
  intro v
  have hv := bracket_pos v
  have hg' := hg v
  have hf' := hf v
  have hd := Real.rpow_nonneg (norm_nonneg (v-x)) (-α)
  unfold potential Relaxation.weight
  by_cases he : v ∈ closedBall x 1
  · rw [hx v he]
    rw [mem_closedBall,dist_eq_norm] at he
    have ha : bracket v ≤ 2*bracket x := by
      linarith only [bracket_le_dist_add v x,he,bracket_ge_one x]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le ha _) hg') hd
  rw [mem_closedBall,dist_eq_norm] at he
  have h₁ : ‖v-x‖^(-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge he)
    (neg_nonpos.mpr hα.le)
  exact le_add_of_nonneg_of_le (by positivity)
    ((mul_le_of_le_one_right (by positivity) h₁).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v) hn) hg'))

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
