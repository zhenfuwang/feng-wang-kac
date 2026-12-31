import FengWangKac.BoltzmannHSUdLower

/-! # Time-weighted third differences at the first large maximum -/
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
open Regularized

theorem joint_inc (hu : Joint u T) (x : Velocity) :
    Joint (fun r => inc x (u r)) T := by
  unfold Joint at hu
  have hc := ContinuousOn.comp hu (f := fun y : ℝ × Velocity => (y.1,y.2+x)) (by fun_prop)
    (show MapsTo (fun y : ℝ × Velocity => (y.1,y.2+x)) (Icc 0 T ×ˢ (univ : Set Velocity))
      (Icc 0 T ×ˢ (univ : Set Velocity)) from fun _ hy => ⟨hy.1,mem_univ _⟩)
  exact hc.sub hu

theorem derivative_inc (hu : ∀ w, HasDerivWithinAt (fun r => u r w) (f w) (Icc 0 T) t)
    (x v : Velocity) :
    HasDerivWithinAt (fun r => inc x (u r) v) (inc x f v) (Icc 0 T) t :=
  (hu (v+x)).sub (hu v)

theorem high_contact (hu : Strip b γ u T M C a) (m : Mesh x y z h) (hB : 0 ≤ B)
    (ht : t ∈ Icc 0 T) (hv : B < t*cube x y z (u t) v) :
    ∃ r ∈ Ioc 0 T, ∃ w, B < r*cube x y z (u r) w ∧
      (∀ y₀, cube x y z (u r) y₀ ≤ cube x y z (u r) w) ∧
      0 ≤ cube x y z (u r) w + r*cube x y z (Decay.collision (full b γ) (u r) (u r)) w := by
  let P (r : ℝ) (w : Velocity) := B - r*cube x y z (u r) w
  have hj : Joint (fun r => cube x y z (u r)) T :=
    joint_inc (joint_inc (joint_inc (show Joint u T from hu.joint) z) y) x
  have hc : Joint P T := continuousOn_const.sub (continuousOn_fst.mul hj)
  have hi (v) : 0 ≤ P 0 v := by simpa only [P,zero_mul,sub_zero]
  have hM := (hu.data t ht).ctrl.pos
  have hT := hu.time
  have hl : FarNonnegative P T := by
    apply far_of_tail (by positivity : 0 ≤ T*(257*M*h^2))
    intro s hs w
    have hp := tail_pos 8 w
    have he := mul_le_mul hs.2 (cube_bound (hu.data s hs).second m w) (abs_nonneg _) hT
    unfold P
    linarith only [hB,he,mul_le_mul_of_nonneg_left (le_abs_self (cube x y z (u s) w)) hs.1]
  obtain ⟨r,hr,w,hw,hm⟩ := negative_minimum hc hi hl ht (show P t v < 0 from sub_neg.mpr hv)
  refine ⟨r,hr,w,sub_neg.mp hw,fun w₀ =>
    (mul_le_mul_iff_right₀ hr.1).mp
      ((sub_le_sub_iff_left B).mp (hm r (Ioc_subset_Icc_self hr) w₀)),?_⟩
  have hd := derivative_inc (derivative_inc (derivative_inc
    (hu.equation r (Ioc_subset_Icc_self hr)) z) y) x w
  have hh := (((hasDerivAt_id' r).hasDerivWithinAt.mul hd).const_sub B)
  have he := derivative_at_minimum hr.1 hr.2 hh (fun s hs => hm s hs w)
  simp only [one_mul,neg_nonpos,cube] at he ⊢
  exact he

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
