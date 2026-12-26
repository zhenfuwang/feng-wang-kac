import FengWangKac.RotationTriangular

/-!
# Removing the lower modes of a homogeneous polynomial

Multiplication by a radial function preserves each angular eigenvalue.
The inverse of the shifted angular Laplacian on the lower modes
is therefore just division by the difference of the eigenvalues.
-/

noncomputable section
open scoped ContDiff
open Finset

namespace FengWangKac.Rotation.Solid

def Mode (a : ℝ) (f : Velocity → ℝ) :=
  ContDiff ℝ ∞ f ∧ ∀ x, lap f x = -a * f x

variable {a b : ℝ} {f g : Velocity → ℝ} {s : Finset ℝ} {q : ℝ → Velocity → ℝ}

theorem Mode.zero (a : ℝ) : Mode a (fun _ => 0) :=
  ⟨contDiff_const,fun x => by simp [lap_scalar]⟩

theorem Mode.add (hf : Mode a f) (hg : Mode a g) : Mode a (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1,fun x => ?_⟩
  rw [lap_plus hf.1 hg.1,hf.2,hg.2,mul_add]

theorem Mode.scale (hf : Mode a f) (c : ℝ) : Mode a (fun x => c * f x) := by
  refine ⟨contDiff_const.mul hf.1,fun x => ?_⟩
  rw [lap_product contDiff_const hf.1,lap_scalar,hf.2]
  simp only [pair,X_scalar,zero_mul,sum_const_zero]
  ring

theorem Mode.radial (hf : Mode a f) : Mode a (fun x => rad x * f x) := by
  refine ⟨rad_smooth.mul hf.1,fun x => ?_⟩
  have hh (i : Fin 3) : X i rad = fun _ => 0 := funext (X_rad i)
  have hl : lap rad x = 0 := by simp only [lap,hh,X_scalar,sum_const_zero]
  rw [lap_product rad_smooth hf.1,hl,hf.2]
  simp only [pair,hh,zero_mul,sum_const_zero]
  ring

theorem modes_sum (h : ∀ a ∈ s, Mode a (q a)) :
    ContDiff ℝ ∞ (fun x => ∑ a ∈ s, q a x) ∧
    ∀ x, lap (fun y => ∑ a ∈ s, q a y) x = ∑ a ∈ s, -a * q a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lap_scalar,contDiff_const]
  | @insert a s ha ih =>
    obtain ⟨hc,he⟩ := ih (fun b hb => h b (mem_insert_of_mem hb))
    have h₁ := h a (mem_insert_self _ _)
    simp only [sum_insert ha]
    exact ⟨h₁.1.add hc,fun x => by rw [lap_plus h₁.1 hc,h₁.2,he]⟩

theorem cancel_lower (hf : ContDiff ℝ ∞ f)
    (he : ∀ x, lap f x = -b * f x + rad x * ∑ a ∈ s, q a x)
    (h : ∀ a ∈ s, Mode a (q a)) (hb : ∀ a ∈ s, a < b) :
    ∃ r : ℝ → Velocity → ℝ, (∀ a ∈ s, Mode a (r a)) ∧
      Mode b (fun x => f x + (-1) * ∑ a ∈ s, r a x) := by
  let r := fun a x => (b-a)⁻¹ * (rad x * q a x)
  have hr : ∀ a ∈ s, Mode a (r a) := fun a ha => (h a ha).radial.scale _
  obtain ⟨hc,hl⟩ := modes_sum hr
  have hs := (contDiff_const (c := (-1:ℝ))).mul hc
  refine ⟨r,hr,hf.add hs,fun x => ?_⟩
  have hid : (∑ a ∈ s, -a * r a x) + b * (∑ a ∈ s, r a x) = rad x * ∑ a ∈ s, q a x := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have hd := sub_pos.mpr (hb a ha)
    rw [← add_mul,neg_add_eq_sub]
    unfold r
    field_simp
  rw [lap_plus hf hs,lap_product contDiff_const hc,lap_scalar,hl,he]
  simp only [pair,X_scalar,zero_mul,sum_const_zero]
  linarith only [hid]

end FengWangKac.Rotation.Solid
