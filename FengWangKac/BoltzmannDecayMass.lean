import FengWangKac.BoltzmannDecayCancellation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Mass preservation for classical solutions with weighted regularity -/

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

theorem ClassicalFlow.mass_derivative (h : ClassicalFlow b γ u T L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => ∫ v, u s v) 0 t := by
  have h₀ := Ioo_subset_Icc_self ht
  have hj := h.second h₀
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  let q := fun s => collision (full b γ) (u s) (u s)
  have hq : (∫ v, q t v) = 0 := hj.zero_mass hj hb hγ (by decide)
  rw [← hq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := u) (F' := q) (μ := volume) hε ?_ (h.integrable h₀)
    (hj.collision_int hj hb hγ (fun _ => le_rfl) (by decide)).aestronglyMeasurable
    ?_ ((tail_int (by decide : 4 ≤ 12)).const_mul (budget 12 b γ L)) ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (h.integrable hs).aestronglyMeasurable
  · filter_upwards with v s hs
    have hr : Jet (2*12) 4 (u s) L := h.smooth _ (Ioo_subset_Icc_self (he hs))
    exact (Real.norm_eq_abs _).trans_le (hr.rhs hb hγ (by decide) v)
  filter_upwards with v s hs
  exact (h.equation _ (Ioo_subset_Icc_self (he hs)) v).hasDerivAt
    (Icc_mem_nhds (he hs).1 (he hs).2)

theorem ClassicalFlow.mass (h : ClassicalFlow b γ u T L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T) :
    (∫ v, u t v) = ∫ v, u 0 v := by
  rcases ht.1.eq_or_lt with hz|hp
  · rw [← hz]
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope (fun r => ∫ v, u r v) (fun _ => (0:ℝ))
    hp (h.mass_continuous.mono (Icc_subset_Icc le_rfl ht.2))
    (fun r hr => h.mass_derivative hb hγ ⟨hr.1,hr.2.trans_le ht.2⟩)
  rw [sub_zero] at hs
  exact sub_eq_zero.mp (by simpa only [zero_mul] using (div_eq_iff hp.ne').mp hs.symm)

end Decay

end FengWangKac.Boltzmann
