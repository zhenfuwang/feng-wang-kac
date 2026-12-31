import FengWangKac.BoltzmannHSUgShape

/-! # Finite-difference estimates for sums, rescaling and local angular cancellation -/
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
theorem branch_plus (xs : List Velocity) (f g : Velocity → ℝ) :
    branch xs (f+g) = branch xs f + branch xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [branch,branch,branch,ih]
    funext v
    simp only [inc,Pi.add_apply,add_sub_add_comm]

theorem branch_minus (xs : List Velocity) (f g : Velocity → ℝ) :
    branch xs (f-g) = branch xs f - branch xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [branch,branch,branch,ih]
    funext v
    simp only [inc,Pi.sub_apply,sub_sub_sub_comm]

theorem Shape.add (hf : Shape k d M f) (hg : Shape k d L g) :
    Shape k d (M+L) (f+g) := by
  intro xs hw hn v
  rw [branch_plus,Pi.add_apply,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf hw hn v) (hg hw hn v))

theorem Shape.scale (hf : Shape k d M f) (a : ℝ) :
    Shape k d (|a| * M) (a • f) := by
  intro xs hw hn v
  change |branch xs (fun v => a*f v) v| ≤ _
  rw [branch_scale,abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf hw hn v) (abs_nonneg a)).trans_eq (by ring)

theorem Shape.continuous (hf : Shape k (d+1) M f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun v => Metric.continuousAt_iff.mpr fun ε hε => ?_
  have hM := hf.nonneg
  have hp : 0 < M+1 := by positivity
  refine ⟨min 1 (ε/(M+1)),by positivity,fun w hw => ?_⟩
  rw [dist_eq_norm] at hw
  have hi := (hf.step (lt_min_iff.mp hw).1.le).size.bound v
  rw [inc,add_sub_cancel] at hi
  rw [dist_eq_norm,Real.norm_eq_abs]
  have hh := (lt_div_iff₀ hp).mp (lt_min_iff.mp hw).2
  linarith [norm_nonneg (w-v)]

theorem Shape.second (hf : Shape k (d+2) M f) : Second k f M := by
  refine ⟨hf.continuous,hf.size,fun {x} hx v => ?_,fun {x y} hx hy v => ?_⟩
  · exact (hf.first hx v).trans_eq (by ring)
  exact ((hf.step hx).first hy v).trans_eq (by ring)

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
