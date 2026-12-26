import FengWangKac.RotationHomogeneous

/-!
# Triangular action on homogeneous polynomials

The top eigenvalue is n(n+1). The remainder is the squared radius
times a homogeneous polynomial of degree two less.
-/

noncomputable section
open scoped ContDiff

namespace FengWangKac.Rotation.Solid

def level (n : ℕ) : ℝ := (n:ℝ) * (n+1 : ℝ)

theorem level_lt {m n : ℕ} (h : m < n) : level m < level n := by
  have h' : (m:ℝ) < n := by exact_mod_cast h
  unfold level
  nlinarith

theorem lap_scalar (c : ℝ) (x : Velocity) : lap (fun _ => c) x = 0 := by
  simp [lap,X_scalar]

variable {n : ℕ} {p : Velocity → ℝ}

theorem Hom.low (hp : Hom n p) (hn : n ≤ 1) (x : Velocity) :
    lap p x = -level n * p x := by
  induction hp with
  | zero | scalar => simp [level,lap_scalar]
  | add hf hg ih ik =>
    rw [lap_plus hf.smooth hg.smooth,ih hn,ik hn,mul_add]
  | @mul m f i hf _ =>
    obtain ⟨c,rfl⟩ := hf.constant (by omega)
    obtain rfl : m = 0 := by omega
    rw [lap_product (coord_smooth i) contDiff_const,lap_coord,lap_scalar]
    simp [pair,X_scalar,level]
    ring

theorem Hom.second (hp : Hom n p) :
    ∃ q, Hom (n-2) q ∧ ∀ x, lap p x = -level n * p x + rad x * q x := by
  induction hp with
  | zero => exact ⟨_,.zero _,by simp [lap_scalar]⟩
  | scalar => exact ⟨_,.zero _,by simp [lap_scalar,level]⟩
  | add hf hg ih ik =>
    obtain ⟨_,ha,h₁⟩ := ih
    obtain ⟨_,hb,h₂⟩ := ik
    refine ⟨_,ha.add hb,fun x => ?_⟩
    rw [lap_plus hf.smooth hg.smooth,h₁,h₂]
    ring
  | @mul m f i hf ih =>
    have aux : ∃ q, Hom (m-1) q ∧ ∀ x, coord i x * lap f x =
        -level m * (coord i x * f x) + rad x * q x := by
      by_cases hm : m ≤ 1
      · refine ⟨_,.zero _,fun x => ?_⟩
        rw [hf.low hm]
        ring
      obtain ⟨_,hg,he⟩ := ih
      have hh := Hom.mul i hg
      rw [show m-2+1 = m-1 by omega] at hh
      refine ⟨_,hh,fun x => ?_⟩
      rw [he]
      ring
    obtain ⟨_,hq,h₁⟩ := aux
    obtain ⟨_,hr,h₂⟩ := hf.first i
    rw [show m+1-2 = m-1 by omega]
    refine ⟨_,hq.add (hr.scale 2),fun x => ?_⟩
    rw [lap_product (coord_smooth i) hf.smooth,lap_coord,h₁,h₂]
    simp only [level,Nat.cast_add,Nat.cast_one]
    ring

end FengWangKac.Rotation.Solid
