import FengWangKac.BoltzmannHSUdClassical
import FengWangKac.BoltzmannRelaxationOdd
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Rotating one frame column while keeping the recoil direction fixed -/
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

open Regularized.Transport

def radius (v : Velocity) := 2 + ‖v‖

theorem radius_two (v : Velocity) : 2 ≤ radius v := le_add_of_nonneg_right (norm_nonneg _)

theorem radius_pos (v : Velocity) : 0 < radius v := zero_lt_two.trans_le (radius_two _)

def point (v z : Velocity) : Prop := ‖z‖ = radius v ∧ ⟪v,z⟫_ℝ = 0

theorem exists_point (v : Velocity) : ∃ z, point v z := by
  obtain ⟨z,hz,he⟩ := Relaxation.perpendicular v (radius v • (pole : Velocity))
  rw [norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (radius_pos _).le] at hz
  exact ⟨z,hz.symm,he⟩

theorem axis_lip (F : Frame) (t s : ℝ) :
    ‖axisAt false F s - axisAt false F t‖ ≤ |s-t| := by
  have hi (x : ℝ) : ‖deriv (axisAt false F) x‖ ≤ 1 := by
    obtain ⟨V,hV⟩ := rotate_path false x
    rw [(axis_derivative _ _ _).deriv,← (hV F).2.2]
    exact (normal_norm _).le
  simpa only [one_mul,Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (axis_derivative false F x).differentiableAt)
      (fun x _ => hi x) (mem_univ t) (mem_univ s)

theorem align (F : Frame) (v : Velocity) :
    ∃ t ∈ Icc (-π) π, ∃ m ≥ (0:ℝ),
      v - m • axisAt false F t = ⟪v,side F⟫_ℝ • side F := by
  let z : ℂ := ⟨⟪v,ray F⟫_ℝ,⟪v,normal F⟫_ℝ⟩
  refine ⟨z.arg,⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,‖z‖,norm_nonneg _,?_⟩
  have he : axisAt false F z.arg = cos z.arg • ray F + sin z.arg • normal F := rfl
  rw [he,smul_add,smul_smul,smul_smul,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  change v - (⟪v,ray F⟫_ℝ • ray F + ⟪v,normal F⟫_ℝ • normal F) = _
  rw [sub_eq_iff_eq_add]
  exact (resolve F v).symm.trans (by abel)

theorem near_axis (F : Frame) (v : Velocity) (hr : |r-‖v‖| ≤ 3)
    (hs : |⟪v,side F⟫_ℝ| ≤ 1) :
    ∃ t ∈ Icc (-π) π, ‖v - r • axisAt false F t‖ ≤ 5 := by
  obtain ⟨t,ht,m,hm,he⟩ := align F v
  let u := axisAt false F t
  have hu : ‖u‖ = 1 := axis_unit false F t
  have hp : ‖v-m • u‖ ≤ 1 := by
    unfold u
    rw [he,norm_smul,side_norm,Real.norm_eq_abs,mul_one]
    exact hs
  have hv := (abs_norm_sub_norm_le v (m • u)).trans hp
  rw [norm_smul,hu,mul_one,Real.norm_of_nonneg hm,abs_le] at hv
  rw [abs_le] at hr
  have hi : |m-r| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨t,ht,(norm_sub_le_norm_sub_add_norm_sub v (m • u) (r • u)).trans ?_⟩
  rw [← sub_smul,norm_smul,hu,mul_one,Real.norm_eq_abs]
  linarith

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
