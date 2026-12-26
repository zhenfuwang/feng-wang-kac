import FengWangKac.SharpFirstSpatial
import FengWangKac.SharpFirstCompact

/-! # Spatial derivatives of both test families for the shifted entropy -/

noncomputable section
open Real Set
open scoped ContDiff
namespace FengWangKac.Sharp.First
open Higher HigherBernstein Bernstein

variable {k : ℕ} {f g : ℝ → Velocity → ℝ}

namespace Spatial

theorem scalar (k : ℕ) (c : ℝ) : Spatial k (fun _ _ => c) := constant k contDiff_const

theorem sub (h : Spatial k f) (l : Spatial k g) : Spatial k (fun t v => f t v - g t v) :=
  (h.add ((scalar k (-1)).mul l)).congr fun _ _ _ => by ring

theorem inv (h : Spatial k f) (hu : ∀ t, 0 ≤ t → ∀ v, f t v ≠ 0) :
    Spatial k (fun t v => (f t v)⁻¹) := by
  induction k with
  | zero =>
    exact zero (fun t ht => (h.smooth t ht).inv (hu t ht))
      (h.joint.inv₀ fun z hz => hu z.1 hz.1 z.2)
  | succ k ih =>
    have hi := ih h.lower
    refine hi.extend fun i => ?_
    refine (((scalar k (-1)).mul (hi.mul hi)).mul (h.step i)).congr ?_
    intro t ht v
    have hd := (hasDerivAt_inv (hu t ht v)).comp_hasFDerivAt v (h.diff t ht v).hasFDerivAt
    change _ = fderiv ℝ ((fun x : ℝ => x⁻¹) ∘ f t) v (basis i)
    rw [hd.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
    simp only [D,← inv_pow]
    ring

theorem div (h : Spatial k f) (l : Spatial k g) (hu : ∀ t, 0 ≤ t → ∀ v, g t v ≠ 0) :
    Spatial k (fun t v => f t v / g t v) :=
  (h.mul (l.inv hu)).congr fun _ _ _ => (div_eq_mul_inv _ _).symm

theorem logarithm (h : Spatial k f) (hu : ∀ t, 0 ≤ t → ∀ v, f t v ≠ 0) :
    Spatial k (fun t v => log (f t v)) := by
  induction k with
  | zero =>
    exact zero (fun t ht => (h.smooth t ht).log (hu t ht))
      (h.joint.log fun z hz => hu z.1 hz.1 z.2)
  | succ k ih =>
    refine (ih h.lower).extend fun i => ?_
    refine ((h.lower.inv hu).mul (h.step i)).congr ?_
    intro t ht v
    have hd := (h.diff t ht v).hasFDerivAt.log (hu t ht v)
    change _ = fderiv ℝ (fun x => log (f t x)) v (basis i)
    rw [hd.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rfl

end Spatial

theorem spatial_tests (hg : Spatial k g) (hf : Spatial k f)
    (hn : ∀ t, 0 ≤ t → ∀ v, 0 ≤ g t v) (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v)
    {χ : Velocity → ℝ} (hs : ContDiff ℝ ∞ χ) :
    Spatial k (localSlope χ g f) ∧ Spatial k (localOffset χ g f) := by
  have hr := (hg.add hf).div ((Spatial.scalar k 2).mul hf)
    (fun t ht v => (mul_pos zero_lt_two (hp t ht v)).ne')
  have hs' := hr.logarithm fun t ht v => (div_pos
    (add_pos_of_nonneg_of_pos (hn t ht v) (hp t ht v)) (mul_pos zero_lt_two (hp t ht v))).ne'
  have hw := Spatial.constant k hs
  exact ⟨hw.mul hs',hw.mul ((hs'.add (Spatial.scalar k 1)).sub
    (hg.div hf fun t ht v => (hp t ht v).ne'))⟩

end FengWangKac.Sharp.First
