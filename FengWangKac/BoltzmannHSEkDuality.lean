import FengWangKac.BoltzmannHSEkDualCollision

/-! # Passing from bounded dual cubic tests to a three-halves integral estimate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Temporal
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.ClassicalUpgrade

variable {v w z : Velocity} {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {B C D I K L M T a c A s t r γ ν₀ l Λ : ℝ}
variable {β : ℝ → ℝ} {b : Angular} {X : Spin}

namespace Dual

theorem three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3/2:ℝ) = √x ^ 3 := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hx]
  norm_num

theorem duality (hm : Measurable f) (hi : Integrable f) (hn : ∀ v, 0 ≤ f v)
    (hb : ∀ v, f v ≤ M) (hk : 0 ≤ K)
    (hh : ∀ g, Admissible g → Expected volume (fun v => f v * g v) K) :
    Expected volume (fun v => f v ^ (3/2:ℝ)) (K ^ (3/2:ℝ)) := by
  have hs (v : Velocity) : √(f v)^3 = f v * √(f v) := by
    rw [pow_succ,Real.sq_sqrt (hn v)]
  have hj : Integrable (fun v => √(f v)^3) := by
    refine (hi.mul_const (√M)).mono' (hm.sqrt.pow_const 3).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ √(f v)^3),hs]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb v)) (hn v)
  simp_rw [three_halves (hn _)]
  refine ⟨hj,?_⟩
  let Y := ∫ v, √(f v)^3
  have hy : 0 ≤ Y := integral_nonneg fun v => by positivity
  rcases hy.eq_or_lt with he|he
  · change Y ≤ _
    rw [← he]
    positivity
  let a := Y ^ (1/3:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hy' : a^3 = Y := by
    unfold a
    rw [← Real.rpow_mul_natCast he.le,show (1/3:ℝ)*((3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  let g := fun v => a⁻¹ * √(f v)
  have hg : Admissible g := by
    refine ⟨measurable_const.mul hm.sqrt,fun v => by unfold g; positivity,?_⟩
    simp only [g,mul_pow]
    refine ⟨hj.const_mul _,?_⟩
    rw [integral_const_mul,inv_pow,hy']
    exact (inv_mul_cancel₀ he.ne').le
  have hle := (hh g hg).le
  have heq : (fun v => f v*g v) = fun v => a⁻¹ * √(f v)^3 := by
    ext v
    rw [hs]
    unfold g
    ring
  rw [heq,integral_const_mul] at hle
  change a⁻¹ * Y ≤ K at hle
  have ha' : a^2 ≤ K := by
    rw [← hy',pow_succ,mul_comm,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one] at hle
    exact hle
  change Y ≤ K ^ (3/2:ℝ)
  rw [← hy',three_halves hk]
  exact pow_le_pow_left₀ ha.le ((Real.le_sqrt ha.le hk).mpr ha') _

theorem estimate (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : FirstMoment b) (hB : Expected volume (fun v => f v^3) B)
    (hi : information f ≤ I) :
    Expected volume (fun v => |softQ b γ f v| ^ (3/2:ℝ)) (cap b γ B I ^ (3/2:ℝ)) := by
  have ht := collision hf hγ hb hB hi
  have hm : Measurable (softQ b γ f) := by
    rw [← Decay.collision_self b γ hf.density]
    exact Decay.collision_meas _ hf.continuous.measurable hf.continuous.measurable
  have hk : 0 ≤ cap b γ B I :=
    mul_nonneg (by norm_num) (mul_nonneg
      (mul_nonneg zero_le_two (unitCost_nonneg hf hB hi γ)) hb.nonneg)
  exact duality hm.abs ht.integrable (fun _ => abs_nonneg _)
    (hf.collision_bound hb.folded hγ) hk (fun _ => tested_collision hf hγ hb hB hi)

end Dual

end Fisher.Temporal
end FengWangKac.Boltzmann
