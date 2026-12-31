import FengWangKac.BoltzmannHSUeExclude

/-! # Maximum arguments for arbitrary lists of spatial increments -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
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

open Regularized

theorem branch_joint (hu : Joint u T) (xs : List Velocity) :
    Joint (fun t => branch xs (u t)) T := by
  induction xs with
  | nil => exact hu
  | cons _ _ ih => exact joint_inc ih _

theorem branch_deriv (hu : ∀ w, HasDerivWithinAt (fun r => u r w) (f w) (Icc 0 T) t)
    (xs : List Velocity) (v : Velocity) :
    HasDerivWithinAt (fun r => branch xs (u r) v) (branch xs f v) (Icc 0 T) t := by
  induction xs generalizing v with
  | nil => exact hu v
  | cons x xs ih => exact derivative_inc ih x v

theorem contact (hs : Strip b γ u T L K R)
    (ht : t ∈ Icc 0 T) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hF : ∀ r ∈ Icc 0 T, Size 8 M (branch xs (u r)))
    (hv : B < t*branch xs (u t) v) :
    ∃ r ∈ Ioc 0 T, ∃ w, B < r*branch xs (u r) w ∧
      (∀ y₀, branch xs (u r) y₀ ≤ branch xs (u r) w) ∧
      0 ≤ branch xs (u r) w + r*branch xs (Decay.collision (full b γ) (u r) (u r)) w := by
  let P (r : ℝ) (w : Velocity) := B - r*branch xs (u r) w
  have hj := branch_joint (show Joint u T from hs.joint) xs
  have hc : Joint P T := continuousOn_const.sub (continuousOn_fst.mul hj)
  have hi (v) : 0 ≤ P 0 v := by simpa only [P,zero_mul,sub_zero]
  have hT := hs.time
  have hl : FarNonnegative P T := by
    apply far_of_tail (by positivity : 0 ≤ T*M)
    intro r hr w
    have he := mul_le_mul hr.2 (hF r hr w) (abs_nonneg _) hT
    unfold P
    linarith only [hB,he,mul_le_mul_of_nonneg_left (le_abs_self (branch xs (u r) w)) hr.1]
  obtain ⟨r,hr,w,hw,hm⟩ := negative_minimum hc hi hl ht (show P t v < 0 from sub_neg.mpr hv)
  refine ⟨r,hr,w,sub_neg.mp hw,fun w₀ =>
    (mul_le_mul_iff_right₀ hr.1).mp
      ((sub_le_sub_iff_left B).mp (hm r (Ioc_subset_Icc_self hr) w₀)),?_⟩
  have hd := branch_deriv (hs.equation r (Ioc_subset_Icc_self hr)) xs w
  have hh := (((hasDerivAt_id' r).hasDerivWithinAt.mul hd).const_sub B)
  have he := derivative_at_minimum hr.1 hr.2 hh (fun s hs => hm s hs w)
  simpa only [one_mul,neg_nonpos] using he

theorem Barrier.positive_bound (hB : Barrier b d M ν₀ l γ T c A B)
    (ha : α ∈ Icc (0:ℝ) 1) (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hu : ∀ r ∈ Icc (0:ℝ) T, Holder 8 α M (d+2) (u r))
    (hg : ∀ r ∈ Icc (0:ℝ) T, TwoGaussians (u r) c C a A) (hs : Strip b γ u T L K R)
    (hh : Small h) (hw : Fits xs h) (hn : xs.length = d+2+2)
    (ht : t ∈ Icc 0 T) (v : Velocity) :
    t*branch xs (u t) v ≤ B*h^(order (d+2) α)*h^(gain ν₀) := by
  by_contra! hv
  have h₀ := hh.1.1
  have hp := hB.positive
  have he := budget_nonneg 8 (d+2) (hu _ ht).nonneg
  have hi (r) (hr : r ∈ Icc (0:ℝ) T) := (hu _ hr).high ha hh.1 hw (by omega) hn.le
  obtain ⟨r,hr,w,hw',hm,hd⟩ := contact hs ht (by positivity)
    (show 0 ≤ budget 8 (d+2) M*h^(order (d+2) α) by positivity) hi hv
  have hr' := Ioc_subset_Icc_self hr
  exact hB.exclude (hu _ hr') ha hh hr hw hn (hs.data _ hr') (hg _ hr') hm hγ hb hw' hd

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
