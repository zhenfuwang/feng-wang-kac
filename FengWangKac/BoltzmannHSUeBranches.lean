import FengWangKac.BoltzmannHSUeRecoil

/-! # Lists of translations and directional derivatives -/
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

def branch : List Velocity → (Velocity → ℝ) → Velocity → ℝ
  | [], f => f
  | x :: xs, f => inc x (branch xs f)

def along (ξ : Velocity) (f : Velocity → ℝ) (v : Velocity) := fderiv ℝ f v ξ

def directions : List Velocity → (Velocity → ℝ) → Velocity → ℝ
  | [], f => f
  | ξ :: xs, f => directions xs (along ξ f)

def Fits (xs : List Velocity) (h : ℝ) : Prop := ∀ x ∈ xs, ‖x‖ ≤ h

theorem fits_nil (h : ℝ) : Fits [] h := by simp [Fits]

theorem fits_cons : Fits (x :: xs) h ↔ ‖x‖ ≤ h ∧ Fits xs h := by simp [Fits]

theorem Fits.weaken (hw : Fits xs h) (he : h ≤ r) : Fits xs r := fun x hx => (hw x hx).trans he

theorem Fits.scale (hw : Fits xs 1) (hp : 0 ≤ p) :
    Fits (xs.map (fun x => p • x)) p := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact displacement (hw _ hx) hp

theorem branch_cont (hf : Continuous f) (xs : List Velocity) : Continuous (branch xs f) := by
  induction xs with
  | nil => exact hf
  | cons _ _ ih => exact inc_cont ih _

theorem branch_c1 (hf : ContDiff ℝ 1 f) (xs : List Velocity) :
    ContDiff ℝ 1 (branch xs f) := by
  induction xs with
  | nil => exact hf
  | cons x xs ih =>
    exact (ih.comp (contDiff_id.add (contDiff_const (c := x)))).sub ih

theorem along_branch (hf : ContDiff ℝ 1 f) (ξ : Velocity) (xs : List Velocity) :
    along ξ (branch xs f) = branch xs (along ξ f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [branch,branch,← ih]
    funext v
    rw [along,inc_derivative _ ((branch_c1 hf xs).differentiable le_rfl)]
    rfl

theorem branch_mean (hf : ContDiff ℝ 1 f) (hh : 0 < h) (ξ : Velocity)
    (xs : List Velocity) (v : Velocity) :
    ∃ r ∈ Ioo (0:ℝ) h, branch ((h • ξ) :: xs) f v =
      h * branch xs (along ξ f) (v+r • ξ) := by
  obtain ⟨r,hr,he⟩ := diff_mean (branch_c1 hf xs) ξ hh v
  refine ⟨r,hr,?_⟩
  rw [← along_branch hf,along,← he,branch,diff,inc,mul_div_cancel₀ _ hh.ne']

theorem unit_step (hh : 0 < h) (hx : ‖x‖ ≤ h) : ∃ ξ : Velocity, ‖ξ‖ ≤ 1 ∧ x = h • ξ := by
  refine ⟨h⁻¹ • x,?_,(smul_inv_smul₀ hh.ne' x).symm⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,inv_mul_le_iff₀ hh,mul_one]
  exact hx

theorem branch_inc (xs : List Velocity) (x : Velocity) (f : Velocity → ℝ) :
    branch xs (inc x f) = inc x (branch xs f) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [branch,ih,branch]
    funext v
    simp only [inc,add_right_comm v y x]
    ring

theorem branch_scale (xs : List Velocity) (C : ℝ) (f : Velocity → ℝ) :
    branch xs (fun v => C*f v) = fun v => C*branch xs f v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [branch,ih,branch]
    funext v
    simp only [inc,mul_sub]

theorem branch_shift (xs : List Velocity) (x : Velocity) (f : Velocity → ℝ) :
    branch xs (fun v => f (v+x)) = fun v => branch xs f (v+x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [branch,ih,branch]
    funext v
    simp only [inc,add_right_comm v y x]

theorem branch_pair (xs : List Velocity) (x : Velocity) (f : Velocity → ℝ) :
    branch xs (fun v => f (v-x)) = fun v => branch xs f (v-x) := by
  simp only [sub_eq_add_neg,branch_shift]

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
