import FengWangKac.KacFisherPropagationSphere

/-!
# The implicit angular step for finite spectral data

On a spherical harmonic the equation is scalar. The radial multiplier
does not change its angular eigenvalue. Comparison gives uniqueness
among all smooth solutions, so the resulting step preserves symmetry.
-/

noncomputable section
open Real Finset
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation
open Rotation Rotation.Solid

variable {s h a : ℝ} {f g : Velocity → ℝ}

theorem resolvent_le (hs : 0 < s) (hh : 0 ≤ h) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hle : ∀ x, resolvent s h f x ≤ resolvent s h g x) : ∀ x, f x ≤ g x := by
  intro x
  obtain ⟨y,_,hy⟩ := resolvent_upper hs hh (hf.sub hg) x
  rw [resolvent_sub hf hg] at hy
  exact sub_nonpos.mp (hy.trans (sub_nonpos.mpr (hle _)))

theorem resolvent_injective (hs : 0 < s) (hh : 0 ≤ h)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, resolvent s h f x = resolvent s h g x) : f = g :=
  funext fun x => le_antisymm (resolvent_le hs hh hf hg (fun y => (he y).le) x)
    (resolvent_le hs hh hg hf (fun y => (he y).ge) x)

theorem resolvent_even (hs : 0 < s) (hh : 0 ≤ h) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, resolvent s h g (-x) = resolvent s h g x) : ∀ x, g (-x) = g x :=
  congrFun (resolvent_injective hs hh (hg.comp contDiff_id.neg) hg
    (fun x => (resolvent_reflect hg s h x).trans (he x)))

theorem resolvent_positive (hs : 0 < s) (hh : 0 ≤ h) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ x, 0 < resolvent s h g x) : ∀ x, 0 < g x := by
  intro x
  obtain ⟨y,_,hy⟩ := resolvent_lower hs hh hg x
  exact (hp y).trans_le hy

def multiplier (s h a : ℝ) (x : Velocity) := (1 + h * rate s x * a)⁻¹

theorem denom_pos (hs : 0 < s) (hh : 0 ≤ h) (ha : 0 ≤ a) (x : Velocity) :
    0 < 1 + h * rate s x * a :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_nonneg hh (rate_nonneg hs x)) ha)

theorem multiplier_smooth (hs : 0 < s) (hh : 0 ≤ h) (ha : 0 ≤ a) :
    ContDiff ℝ ∞ (multiplier s h a) :=
  (contDiff_const.add ((contDiff_const.mul (rate_smooth hs)).mul contDiff_const)).inv
    (fun x => (denom_pos hs hh ha x).ne')

theorem multiplier_tangent (hs : 0 < s) (hh : 0 ≤ h) (ha : 0 ≤ a) (i : Fin 3) (x : Velocity) :
    X i (multiplier s h a) x = 0 := by
  let u := fun t : ℝ => (1 + h * t * a)⁻¹
  have hd : DifferentiableAt ℝ u (rate s x) := by
    unfold u
    fun_prop (disch := exact (denom_pos hs hh ha x).ne')
  have hm := hd.hasFDerivAt.comp x ((rate_smooth hs).differentiable (by simp) x).hasFDerivAt
  change X i (u ∘ rate s) x = 0
  rw [X,hm.fderiv,ContinuousLinearMap.comp_apply,
    show fderiv ℝ (rate s) x (rot i x) = 0 from rate_tangent hs i x,map_zero]

theorem mode_step (hs : 0 < s) (hh : 0 ≤ h) (ha : 0 ≤ a) (hg : Mode a g) :
    Mode a (fun x => multiplier s h a x * g x) := by
  have hm := multiplier_smooth hs hh ha
  have ht (i : Fin 3) : X i (multiplier s h a) = fun _ => 0 :=
    funext (multiplier_tangent hs hh ha i)
  refine ⟨hm.mul hg.1,fun x => ?_⟩
  have hl : lap (multiplier s h a) x = 0 := by simp only [lap,ht,X_scalar,sum_const_zero]
  rw [lap_product hm hg.1,hl,hg.2]
  simp only [pair,ht,zero_mul,sum_const_zero]
  ring

theorem exists_resolvent (hs : 0 < s) (hh : 0 ≤ h) (hf : EvenExpansion f)
    (he : ∀ x, f (-x) = f x) :
    ∃ g : Velocity → ℝ, ContDiff ℝ ∞ g ∧ resolvent s h g = f := by
  obtain ⟨S,q,hq,hex⟩ := hf
  let u := fun a x => multiplier s h a x * q a x
  have ha (a : ℝ) (ha : a ∈ S) : 0 ≤ a := by rcases (hq a ha).1 with h|h <;> linarith
  have hu (a : ℝ) (h : a ∈ S) : Mode a (u a) := mode_step hs hh (ha a h) (hq a h).2
  obtain ⟨hg,hl⟩ := modes_sum hu
  refine ⟨_,hg,funext fun x => ?_⟩
  have hx : f x = ∑ a ∈ S, q a x := by rw [← hex,he]; ring
  rw [resolvent,hl,hx,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun a hmem => ?_
  have hd := denom_pos hs hh (ha a hmem) x
  unfold u multiplier
  field_simp
  ring

end FengWangKac.KacFisherPropagation
