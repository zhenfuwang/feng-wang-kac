import FengWangKac.BoltzmannHSEadStack

/-! # Time-integrable dyadic tails of the ball envelope -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open Fisher.LocalCap Fisher.LocalCap.Nested.Endpoint
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

def tail (m α : ℝ) (u : ℝ → Velocity → ℝ) (n : ℕ) (t : ℝ) :=
  ∑' j, envelope m α (scale 1 (j+n)) (u t)

theorem tail_tends (m α : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :
    Tendsto (fun n => tail m α u n t) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun i => envelope m α (scale 1 i) (u t))

theorem tail_meas (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hm : 1 ≤ m) (n : ℕ) :
    AEStronglyMeasurable (tail m (2+ν₀) u n) (volume.restrict (Ioi 0)) := by
  obtain ⟨_,_,he⟩ := series_limit h hb hu hm
  let g (i : ℕ) (t : ℝ) :=
    ∑ j ∈ Finset.range i, envelope m (2+ν₀) (scale 1 (j+n)) (u t)
  have hi (i : ℕ) : ContinuousOn (g i) (Ici 0) :=
    continuousOn_finset_sum _ fun j _ =>
      time_continuous h (zero_le_one.trans hm) (scale_pos zero_lt_one (j+n)) _
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => ((hi i).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [he] with t ht
  exact ((summable_nat_add_iff n).mpr (ht 1 zero_lt_one).1).hasSum.tendsto_sum_nat

theorem tail_nn (hm : 0 ≤ m) (hd : Density f) (α : ℝ) (i : ℕ) :
    0 ≤ envelope m α (scale 1 i) f :=
  envelope_nn hm hd.integrable hd.nonneg _ (scale_pos zero_lt_one i)

theorem tail_int (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hm : 1 ≤ m) (_hT : 0 ≤ T) (n : ℕ) :
    IntegrableOn (tail m (2+ν₀) u n) (Ioc 0 T) := by
  obtain ⟨R,hR,he⟩ := series_limit h hb hu hm
  have hi : IntegrableOn (fun t => R*(2+(S.limitCost φ t).toReal)) (Ioc 0 T) :=
    ((integrableOn_const (C := (2:ℝ)) measure_Ioc_lt_top.ne).add
      (S.time_budget φ).integrable.integrableOn).const_mul _
  have h₁ := Measure.restrict_mono (μ := volume) (Ioc_subset_Ioi_self (a := 0) (b := T)) le_rfl
  refine hi.mono' ((tail_meas h hb hu hm n).mono_measure h₁) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono h₁ he] with t ht hc
  have h₀ := tail_nn (zero_le_one.trans hm) (h.density t ht.1.le) (2+ν₀)
  unfold tail
  rw [Real.norm_of_nonneg (tsum_nonneg (g := fun j => envelope m (2+ν₀)
    (scale 1 (j+n)) (u t)) (fun _ => h₀ _))]
  obtain ⟨ha,he'⟩ := hc 1 zero_lt_one
  exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun i (_ : i ∈ Finset.range n) =>
    h₀ i))) ((ha.sum_add_tsum_nat_add n).trans_le he')

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
