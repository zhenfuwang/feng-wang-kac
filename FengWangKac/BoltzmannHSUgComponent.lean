import FengWangKac.BoltzmannHSUgRemainder

/-! # Trading a mixed difference for a directional derivative -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
theorem Shape.lim (hf : Shape k 2 M f) (v x : Velocity) :
    Tendsto (fun n => ClassicalUpgrade.diff x (ratio n) f v) atTop (𝓝 (along x f v)) := by
  obtain ⟨_,h⟩ := differential hf v
  rw [along,(h.derivative hf).fderiv]
  exact h x

theorem Shape.branch_limit (hf : Shape k 2 M f) (v x : Velocity) (xs : List Velocity) :
    Tendsto (fun n => branch xs (ClassicalUpgrade.diff x (ratio n) f) v) atTop
      (𝓝 (branch xs (along x f) v)) := by
  induction xs generalizing v with
  | nil => exact hf.lim _ _
  | cons y ys ih => exact (ih (v+y)).sub (ih v)

theorem branch_quotient (x : Velocity) (p : ℝ) (f : Velocity → ℝ)
    (xs : List Velocity) (v : Velocity) :
    branch xs (ClassicalUpgrade.diff x p f) v = branch xs (inc (p • x) f) v / p := by
  induction xs generalizing v with
  | nil => rfl
  | cons y ys ih => simp only [branch,inc,ih,sub_div]

theorem Shape.component (hf : Shape k (d+2) M f) (hx : ‖x‖ ≤ 1) :
    Shape k (d+1) M (along x f) := by
  intro xs hw hn v
  have h₀ := hf.mono le_rfl (show 2 ≤ d+2 by omega) le_rfl
  refine le_of_tendsto (h₀.branch_limit v x xs).abs (Eventually.of_forall fun n => ?_)
  obtain ⟨hp,hp'⟩ := ratio_mem n
  have he := displacement hx hp.le
  have hi := hf.step (he.trans hp')
  have ht := (hi.mono le_rfl le_rfl (mul_le_mul_of_nonneg_left he hf.nonneg)) hw hn v
  rw [branch_quotient,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact ht.trans_eq (by ring)

theorem Shape.derivative (hf : Shape k 2 M f) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    ‖fderiv ℝ f (v+x) - fderiv ℝ f v‖ ≤ M * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm
    (mul_nonneg hf.nonneg (norm_nonneg _)) ?_
  intro ξ hξ
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs]
  exact (((hf.component (d := 0) hξ.le).step hx).size.bound v)

theorem Shape.c1 (hf : Shape k 2 M f) : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_fderiv.mpr ⟨hf.diff,continuous_iff_continuousAt.mpr fun v => ?_⟩
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  have hM := hf.nonneg
  have hp : 0 < M+1 := by positivity
  refine ⟨min 1 (ε/(M+1)),by positivity,fun w hw => ?_⟩
  rw [dist_eq_norm,lt_min_iff,lt_div_iff₀ hp] at hw
  have hi := hf.derivative hw.1.le v
  rw [add_sub_cancel] at hi
  rw [dist_eq_norm]
  exact hi.trans_lt (by linarith [hw.2,norm_nonneg (w-v)])

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
