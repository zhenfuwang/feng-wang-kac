import FengWangKac.SharpSmoothGhostTest
import Mathlib.Analysis.Convex.Mul

/-!
# Adding bounds on conditional integer moments

Each nonnegative variable has an integer moment bounded by the same
power of its given scale. The moment of the sum is bounded by the power
of the sum of the scales, including when some of them are zero.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}

structure Moment (ν : Measure β) (r : ℕ) (g : β → ℝ) (C : ℝ) : Prop where
  scale : 0 ≤ C
  pos : ∀ᵐ t ∂ν, 0 ≤ g t
  meas : AEMeasurable g ν
  integ : Integrable (fun t => g t ^ r) ν
  bound : (∫ t, g t ^ r ∂ν) ≤ C ^ r

namespace Moment

variable {f g : β → ℝ} {C D : ℝ}

theorem zero (hr : 0 < r) : Moment ν r (fun _ => 0) 0 := by
  refine ⟨le_rfl,ae_of_all _ fun _ => le_rfl,aemeasurable_const,?_,?_⟩ <;>
    simp [zero_pow hr.ne']

theorem vanish (hf : Moment ν r f C) (hr : 0 < r) (h : C = 0) :
    f =ᵐ[ν] 0 := by
  have hu := hf.bound
  rw [h,zero_pow hr.ne'] at hu
  have hp := hf.pos.mono fun _ hx => pow_nonneg hx r
  have he := (integral_eq_zero_iff_of_nonneg_ae hp hf.integ).mp
    (le_antisymm hu (integral_nonneg_of_ae hp))
  filter_upwards [he] with t ht
  change f t = 0
  by_contra hne
  exact pow_ne_zero r hne ht

theorem congr (hf : Moment ν r f C) (he : f =ᵐ[ν] g) : Moment ν r g C := by
  have hh : (fun t => f t ^ r) =ᵐ[ν] (fun t => g t ^ r) :=
    he.mono fun _ hx => congrArg (· ^ r) hx
  exact ⟨hf.scale,(hf.pos.and he).mono (fun _ h => h.1.trans_eq h.2),hf.meas.congr he,hf.integ.congr hh,
    (integral_congr_ae hh).symm.trans_le hf.bound⟩

private theorem weighted {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < C) (hd : 0 < D)
    (r : ℕ) :
    (x+y)^r ≤ (C+D)^r * (C/(C+D)*(x^r/C^r) + D/(C+D)*(y^r/D^r)) := by
  have hp := add_pos hc hd
  have H := (convexOn_pow (𝕜 := ℝ) r).2
    (Set.mem_Ici.mpr (div_nonneg hx hc.le)) (Set.mem_Ici.mpr (div_nonneg hy hd.le))
    (show 0 ≤ C/(C+D) by positivity) (show 0 ≤ D/(C+D) by positivity) (by field_simp)
  dsimp only at H
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show C/(C+D)*(x/C) + D/(C+D)*(y/D) = (x+y)/(C+D) by field_simp,
    div_pow,div_pow,div_pow] at H
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (C+D)^r)).mp H

private theorem add_pos_scale (hf : Moment ν r f C) (hg : Moment ν r g D)
    (hc : 0 < C) (hd : 0 < D) : Moment ν r (fun t => f t + g t) (C+D) := by
  have hp := add_pos hc hd
  have hm := hf.meas.add hg.meas
  have hn := hf.pos.and hg.pos |>.mono fun _ h => add_nonneg h.1 h.2
  have hu := (hf.integ.div_const (C^r)).const_mul (C/(C+D))
  have hv := (hg.integ.div_const (D^r)).const_mul (D/(C+D))
  have hw := (hu.add'' hv).const_mul ((C+D)^r)
  have he := hf.pos.and hg.pos |>.mono fun _ h => weighted h.1 h.2 hc hd r
  have hi : Integrable (fun t => (f t + g t)^r) ν := by
    refine hw.mono' (hm.pow_const r).aestronglyMeasurable ?_
    filter_upwards [hn,he] with t hx hy
    rw [Real.norm_of_nonneg (pow_nonneg hx r)]
    exact hy
  refine ⟨hp.le,hn,hm,hi,(integral_mono_ae hi hw he).trans ?_⟩
  rw [integral_const_mul,integral_add hu hv,integral_const_mul,integral_const_mul,
    integral_div,integral_div]
  apply mul_le_of_le_one_right (by positivity)
  have h₁ := mul_le_of_le_one_right (show 0 ≤ C/(C+D) by positivity)
    ((div_le_one (by positivity : 0 < C^r)).mpr hf.bound)
  have h₂ := mul_le_of_le_one_right (show 0 ≤ D/(C+D) by positivity)
    ((div_le_one (by positivity : 0 < D^r)).mpr hg.bound)
  exact (add_le_add h₁ h₂).trans_eq (by field_simp)

theorem add (hf : Moment ν r f C) (hg : Moment ν r g D) (hr : 0 < r) :
    Moment ν r (fun t => f t + g t) (C+D) := by
  rcases hf.scale.eq_or_lt with hc|hc
  · rw [← hc,zero_add]
    refine hg.congr ?_
    filter_upwards [hf.vanish hr hc.symm] with t ht
    simp [ht]
  rcases hg.scale.eq_or_lt with hd|hd
  · rw [← hd,add_zero]
    refine hf.congr ?_
    filter_upwards [hg.vanish hr hd.symm] with t ht
    simp [ht]
  exact hf.add_pos_scale hg hc hd

theorem sum {ι : Type*} (I : Finset ι) {f : ι → β → ℝ} {W : ι → ℝ}
    (hr : 0 < r) (h : ∀ i, Moment ν r (f i) (W i)) :
    Moment ν r (fun t => ∑ i ∈ I, f i t) (∑ i ∈ I, W i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero hr
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih hr

end Moment
end FengWangKac.Sharp.Ghost
