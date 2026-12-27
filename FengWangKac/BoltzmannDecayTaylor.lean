import FengWangKac.BoltzmannDecayTimeGap
import FengWangKac.BoltzmannPacketTaylorWindow

/-! # The integrated quadratic Taylor remainder for local classical solutions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Matching.Tilt

theorem ClassicalFlow.taylor_pointwise (h : ClassicalFlow b γ u T L)
    (hb : b.Folded) (hγ : VerySoft γ) (hf : PositiveDensity (u 0))
    (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    firstError b γ (u 0) (u t) t v ≤ variationCost b γ L * t^2 * tail 6 v := by
  let q := fun s => collision (full b γ) (u s) (u s) v
  have hz := left_mem_Icc.mpr h.time.le
  have hr : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      HasDerivWithinAt (fun r => u r v - (u 0 v + r*q 0)) (q s - q 0) (Icc 0 t) s := by
    have hh : HasDerivAt (fun r => u 0 v + r*q 0) (q 0) s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (q 0)).const_add (u 0 v)
    exact ((h.equation s (hr hs) v).mono hr).sub hh.hasDerivWithinAt
  have hu (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      |q s - q 0| ≤ variationCost b γ L * tail 6 v * t := by
    have hh := h.rhs_gap hb hγ hz (hr hs) v
    rw [sub_zero,abs_of_nonneg hs.1] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hs.2
      (mul_nonneg (variationCost_nonneg _ _ h.initial.nonneg) (tail_pos _ _).le))
  have hh := time_bound (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) hd hu
  have hq : q 0 = softQ b γ (u 0) v := congrFun (collision_self b γ hf) v
  rw [zero_mul,add_zero,sub_self,sub_zero,sub_zero,abs_of_nonneg ht.1,hq] at hh
  exact hh.trans_eq (by ring)

theorem ClassicalFlow.quadratic (h : ClassicalFlow b γ u T L) (hb : b.Folded)
    (hγ : VerySoft γ) (hf : PositiveDensity (u 0)) :
    QuadraticStart b γ (u 0) u T (variationCost b γ L * ∫ v, tail 6 v) := by
  have hn := variationCost_nonneg b γ h.initial.nonneg
  refine ⟨mul_nonneg hn (integral_nonneg fun v => (tail_pos _ v).le),?_⟩
  intro t ht
  have hm := h.initial.continuous.measurable
  have hq : Measurable (softQ b γ (u 0)) := (measurable_angularProjection hm _).mul hm
  have hh : Measurable (firstError b γ (u 0) (u t) t) :=
    ((h.smooth t ht).continuous.measurable.sub (hm.add (measurable_const.mul hq))).abs
  have hi : Expected volume (tail 6) (∫ v, tail 6 v) := ⟨tail_int (by decide),le_rfl⟩
  exact ((hi.scale (mul_nonneg hn (sq_nonneg t))).mono hh
    (fun _ => abs_nonneg _) (h.taylor_pointwise hb hγ hf ht)).trans (by exact le_of_eq (by ring))

end Decay

end FengWangKac.Boltzmann
