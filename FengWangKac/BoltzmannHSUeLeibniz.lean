import FengWangKac.BoltzmannHSUePowers

/-! # A finite-difference product estimate independent of the number of directions -/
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

theorem branch_add (xs : List Velocity) (f g : Velocity → ℝ) :
    branch xs (fun v => f v + g v) = fun v => branch xs f v + branch xs g v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [branch,ih]
    funext v
    simp only [branch,inc]
    ring

theorem branch_product (f g : Velocity → ℝ) (x : Velocity) (xs : List Velocity) (v : Velocity) :
    branch (x::xs) (fun w => g w*f w) v =
      branch xs (fun w => inc x g w*f w) v +
      branch xs (fun w => g (w+x)*inc x f w) v := by
  have hi : inc x (fun w => g w*f w) = fun w => inc x g w*f w + g (w+x)*inc x f w := by
    funext w
    simp only [inc]
    ring
  rw [branch,← branch_inc,hi,branch_add]

def Rule (g f : Velocity → ℝ) (v : Velocity) (h C : ℝ) (n j : ℕ) : Prop :=
  ∀ ⦃ys zs⦄, Fits ys h → Fits zs h → ys.length + zs.length = n →
    j ≤ zs.length → ∀ w, |branch ys g w * branch zs f v| ≤ C

theorem Rule.left (hR : Rule g f v h C (n+1) j) (hx : ‖x‖ ≤ h) :
    Rule (inc x g) f v h C n j := by
  intro ys zs hy hz he hj w
  rw [branch_inc]
  exact hR (fits_cons.mpr ⟨hx,hy⟩) hz (by simp only [List.length_cons]; omega) hj w

theorem Rule.right (hR : Rule g f v h C (n+1) j) (hj : j ≤ 1) (hx : ‖x‖ ≤ h) :
    Rule (fun w => g (w+x)) (inc x f) v h C n 0 := by
  intro ys zs hy hz he _ w
  rw [branch_inc,branch_shift]
  exact hR hy (fits_cons.mpr ⟨hx,hz⟩) (by simp only [List.length_cons]; omega)
    (by simp only [List.length_cons]; omega) (w+x)

theorem product_all (hw : Fits xs h) (hR : Rule g f v h C xs.length 0) :
    |branch xs (fun w => g w*f w) v| ≤ 2^xs.length*C := by
  induction xs generalizing f g with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul]
    exact hR (fits_nil _) (fits_nil _) rfl le_rfl v
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := fits_cons.mp hw
    rw [branch_product]
    exact (abs_add_le _ _).trans ((add_le_add
      (ih hxs (hR.left hx)) (ih hxs (hR.right (by decide) hx))).trans_eq
        (by rw [List.length_cons,pow_succ]; ring))

theorem product_except (hw : Fits xs h) (hR : Rule g f v h C xs.length 1) (hc : 0 ≤ C) :
    |branch xs (fun w => g w*f w) v - branch xs g v * f v| ≤ 2^xs.length*C := by
  induction xs generalizing g with
  | nil => simpa only [branch,sub_self,abs_zero,List.length_nil,pow_zero,one_mul]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := fits_cons.mp hw
    rw [branch_product,branch,← branch_inc,add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add
      (ih hxs (hR.left hx)) (product_all hxs (hR.right le_rfl hx))).trans_eq
        (by rw [List.length_cons,pow_succ]; ring))

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
