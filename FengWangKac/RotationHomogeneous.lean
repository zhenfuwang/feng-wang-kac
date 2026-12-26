import FengWangKac.RotationCoordinates

/-!
# Homogeneous polynomials under rotations

The angular product rule gives a recursion in the homogeneous degree.
-/

noncomputable section
open scoped ContDiff
open Finset

namespace FengWangKac.Rotation.Solid

inductive Hom : ℕ → (Velocity → ℝ) → Prop
  | zero (n : ℕ) : Hom n (fun _ => 0)
  | scalar (c : ℝ) : Hom 0 (fun _ => c)
  | add {n f g} : Hom n f → Hom n g → Hom n (fun x => f x + g x)
  | mul {n f} (i : Fin 3) : Hom n f → Hom (n+1) (fun x => coord i x * f x)

variable {n : ℕ} {p q : Velocity → ℝ}

theorem Hom.smooth (hp : Hom n p) : ContDiff ℝ ∞ p := by
  induction hp with
  | zero | scalar => exact contDiff_const
  | add _ _ hf hg => exact hf.add hg
  | mul i _ hf => exact (coord_smooth i).mul hf

theorem Hom.parity (hp : Hom n p) (x : Velocity) : p (-x) = (-1:ℝ)^n * p x := by
  induction hp with
  | zero | scalar => simp
  | add _ _ hf hg => simp only [hf,hg,mul_add]
  | mul i _ hf =>
    dsimp only
    rw [hf,pow_succ,show coord i (-x) = -coord i x from rfl]
    ring

theorem Hom.scale (hp : Hom n p) (c : ℝ) : Hom n (fun x => c * p x) := by
  induction hp with
  | zero => simp only [mul_zero]; exact .zero _
  | scalar => exact .scalar _
  | add _ _ hf hg => simp_rw [mul_add]; exact hf.add hg
  | mul i _ hf => simp_rw [mul_left_comm c (coord i _)]; exact .mul _ hf

theorem Hom.constant (hp : Hom n p) (hn : n = 0) : ∃ c, p = fun _ => c := by
  induction hp with
  | zero | scalar => exact ⟨_,rfl⟩
  | add _ _ hf hg =>
    obtain ⟨_,rfl⟩ := hf hn
    obtain ⟨_,rfl⟩ := hg hn
    exact ⟨_,rfl⟩
  | mul => omega

theorem X_scalar (i : Fin 3) (c : ℝ) : X i (fun _ => c) = fun _ => 0 := by
  ext x
  simp [X]

theorem pair_plus (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (j : Fin 3) (x : Velocity) :
    pair (coord j) (fun y => p y + q y) x = pair (coord j) p x + pair (coord j) q x := by
  simp only [pair,X_plus _ hp hq,mul_add,sum_add_distrib]

theorem pair_prod (hp : ContDiff ℝ ∞ p) (i j : Fin 3) (x : Velocity) :
    pair (coord j) (fun y => coord i y * p y) x =
      pair (coord j) (coord i) x * p x + coord i x * pair (coord j) p x := by
  unfold pair
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [X_mul k (coord_smooth i) hp]
  ring

theorem Hom.first (hp : Hom n p) (j : Fin 3) :
    ∃ q, Hom (n-1) q ∧ ∀ x, pair (coord j) p x =
      rad x * q x - n * coord j x * p x := by
  induction hp with
  | zero n => exact ⟨_,.zero _,by simp [pair,X_scalar]⟩
  | scalar c => exact ⟨_,.zero _,by simp [pair,X_scalar]⟩
  | add hp hq ih ik =>
    obtain ⟨_,ha,h₁⟩ := ih
    obtain ⟨_,hb,h₂⟩ := ik
    refine ⟨_,ha.add hb,fun x => ?_⟩
    rw [pair_plus hp.smooth hq.smooth,h₁,h₂]
    ring
  | @mul m f i hf ih =>
    have aux : ∃ q, Hom m q ∧ ∀ x, coord i x * pair (coord j) f x =
        rad x * q x - m * coord j x * (coord i x * f x) := by
      by_cases hm : m = 0
      · obtain ⟨_,rfl⟩ := hf.constant hm
        exact ⟨_,.zero _,by simp [hm,pair,X_scalar]⟩
      obtain ⟨_,hg,he⟩ := ih
      have hh := Hom.mul i hg
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hh
      refine ⟨_,hh,fun x => ?_⟩
      rw [he]
      ring
    obtain ⟨_,hq,he⟩ := aux
    by_cases hi : j = i
    · refine ⟨_,hf.add hq,fun x => ?_⟩
      rw [pair_prod hf.smooth,pair_coord,if_pos hi,he,Nat.cast_add,Nat.cast_one]
      ring
    · refine ⟨_,hq,fun x => ?_⟩
      rw [pair_prod hf.smooth,pair_coord,if_neg hi,he,Nat.cast_add,Nat.cast_one]
      ring

end FengWangKac.Rotation.Solid
