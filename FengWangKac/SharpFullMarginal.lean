import FengWangKac.SharpInverseParticle
import FengWangKac.SharpSmoothLocalRates

/-! # Recovery of the full inverse particle rate from the local estimates -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

theorem marginal_self (P : Configuration n → ℝ) : marginalDensity (le_refl n) P = P := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (le_refl n)))
  haveI : IsEmpty (Fin (n-n)) := by rw [Nat.sub_self]; infer_instance
  funext X
  change (∫ Y, P (joinBlocks e (X,Y))) = P X
  rw [Measure.volume_pi_eq_dirac (0 : Configuration (n-n)),integral_dirac]
  congr 1
  funext i
  have hi : e (Sum.inl i) = i := Fin.ext rfl
  exact (congrArg (joinBlocks e (X,0)) hi.symm).trans
    (joinBlocks_apply e (X,0) (Sum.inl i))

theorem LocalRates.finite {F : ℝ → Configuration n → ℝ}
    (h : LocalRates B T F u) (hB : 0 ≤ B) (hT : 0 ≤ T) (hn : 0 < n) :
    FiniteRate B T u F := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hfull (t : ℝ) (ht : t ∈ Icc 0 T) :
      normalizedEntropy (F t) (tensorDensity (u t)) ≤ B / n := by
    have hh := (h.pointwise t ht).entropy hn le_rfl
    rw [marginal_self,div_self hp.ne',one_pow,mul_one,totalEntropy_eq hn,mul_comm] at hh
    exact (le_div_iff₀ hp).mpr hh
  refine ⟨fun t ht => ?_,hfull,?_,?_⟩
  · simpa only [marginal_self] using (h.pointwise t ht).pair hn le_rfl
  · refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact hfull t ht
  · intro t ht k hk hkn
    have hq := (h.pointwise t ht).pair hk hkn
    have hc : (k:ℝ) / n ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hkn)
    have hl := ((h.pointwise t ht).entropy hk hkn).trans
      (mul_le_mul_of_nonneg_left (show ((k:ℝ)/n)^2 ≤ k/(n:ℝ) by
        rw [sq]; exact mul_le_of_le_one_right (by positivity) hc) hB)
    rw [← mul_div_assoc,mul_comm B, mul_div_assoc] at hl
    refine ⟨hq,hl,(hq.pinsker hk).trans (sqrt_le_sqrt ?_)⟩
    rw [mul_assoc,← totalEntropy_eq hk,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl zero_le_two

end FengWangKac.Sharp
