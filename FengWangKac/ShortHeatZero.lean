import FengWangKac.ShortHeat
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The heat Fisher integral up to initial time

Exhaustion by strictly positive lower endpoints gives an integrable
time profile even when the initial density has no weak gradient.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology

namespace FengWangKac.ShortHeat

theorem estimate_from_zero {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    ∃ C > (0:ℝ), ∀ g, Admissible α g →
      IntervalIntegrable (fun s => ∫ x, weightedFisher g s x) volume 0 T ∧
      (∫ s in (0:ℝ)..T, ∫ x, weightedFisher g s x) ≤ C := by
  obtain ⟨C,hC,he⟩ := estimate hα hT
  refine ⟨C,hC,?_⟩
  intro g h
  let R := fun s => ∫ x, weightedFisher g s x
  let a := fun n : ℕ => T * (1 / ((n:ℝ) + 1))
  have ha (n) : 0 < a n := by unfold a; positivity
  have hb (n) : a n ≤ T :=
    mul_le_of_le_one_right hT.le (div_le_one_of_le₀ (le_add_of_nonneg_left
      (Nat.cast_nonneg n)) (by positivity))
  have ht : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
  have hi (n) : IntegrableOn R (Ioc (a n) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hb n)).mp
      (he g h (a n) T (ha n) (hb n) le_rfl).2.1
  have hle (n) : (∫ s in a n..T, R s) ≤ C :=
    (he g h (a n) T (ha n) (hb n) le_rfl).2.2
  have ho : IntegrableOn R (Ioc 0 T) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := C) hi ht ?_
    filter_upwards with n
    refine le_trans (le_of_eq ?_) (hle n)
    rw [intervalIntegral.integral_of_le (hb n)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hs' := (ha n).trans hs.1
    exact Real.norm_of_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _)
      (div_nonneg (sq_nonneg _) (h.flow_pos hs' x).le))
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr ho
  refine ⟨hj,?_⟩
  have hu := intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff' enorm_ne_top).mp hj)
  have he' : Tendsto a atTop (𝓝[Set.uIcc 0 T] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => by
      rw [uIcc_of_le hT.le]
      exact ⟨(ha n).le,hb n⟩⟩
  exact le_of_tendsto ((hu _ left_mem_uIcc).tendsto.comp he') (Eventually.of_forall hle)

end FengWangKac.ShortHeat
