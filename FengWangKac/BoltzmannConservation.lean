import FengWangKac.BoltzmannInvariantTest
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Preservation of the joint law of momentum and kinetic energy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}

open Metric

def Conserves (x y : State n) : Prop :=
  ∀ (g : Velocity × ℝ → ℝ) (hg : MemLp (g ∘ momentumEnergy (N := n)) 2),
    ⟪y,hg.toLp _⟫_ℝ = ⟪x,hg.toLp _⟫_ℝ

theorem Conserves.law_eq (h : Conserves x y) (ix : Integrable x) (iy : Integrable y)
    (px : 0 ≤ x) (py : 0 ≤ y) : momentumEnergyLaw y = momentumEnergyLaw x := by
  letI := momentumEnergyLaw_finite ix
  letI := momentumEnergyLaw_finite iy
  ext s hs
  let A (k : ℕ) := s ∩ closedBall 0 (k:ℝ)
  have ha : Monotone A := fun _ _ h =>
    inter_subset_inter_right _ (closedBall_subset_closedBall (Nat.cast_le.mpr h))
  have hu : s = ⋃ k, A k := by simp only [A,← inter_iUnion,iUnion_closedBall_nat,inter_univ]
  rw [hu,ha.measure_iUnion,ha.measure_iUnion]
  refine iSup_congr fun k => ?_
  have hm : MeasurableSet (A k) := hs.inter measurableSet_closedBall
  let g := (A k).indicator (1 : Velocity × ℝ → ℝ)
  have hg : Measurable g := measurable_one.indicator hm
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (k:ℝ))
    intro z hz
    exact (support_indicator_subset hz).2
  have hl : MemLp (g ∘ momentumEnergy (N := n)) 2 := by
    apply (hasCompactSupport_comp_momentumEnergy hc).memLp_of_bound
      (hg.comp contDiff_momentumEnergy.continuous.measurable).aestronglyMeasurable 1
    filter_upwards with V
    by_cases hv : momentumEnergy V ∈ A k <;> simp [g,hv]
  have he := h g hl
  rw [test_eq,test_eq] at he
  rw [← measureReal_eq_measureReal_iff,← integral_indicator_one hm,← integral_indicator_one hm]
  rw [integral_momentumEnergyLaw iy ((Lp.coeFn_nonneg _).mpr py) hg,
    integral_momentumEnergyLaw ix ((Lp.coeFn_nonneg _).mpr px) hg]
  exact he

theorem Conserves.mass (h : Conserves x y) (ix : Integrable x) (iy : Integrable y)
    (px : 0 ≤ x) (py : 0 ≤ y) : (∫ V, y V) = ∫ V, x V := by
  have he := congrArg (fun μ => ∫ _ : Velocity × ℝ, (1:ℝ) ∂μ) (h.law_eq ix iy px py)
  simp only [integral_momentumEnergyLaw iy ((Lp.coeFn_nonneg _).mpr py) measurable_const,
    integral_momentumEnergyLaw ix ((Lp.coeFn_nonneg _).mpr px) measurable_const,one_mul] at he
  exact he

theorem cutoff_conserves (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (ε : ℝ)
    (ht : 0 ≤ t) (x : State n) : Conserves x ((regularized hn hb hγ ε).flow t x) :=
  fun _ hg => cutoff_invariant hn hb hγ ε ht x hg

theorem evolution_conserves (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (ht : 0 ≤ t) (x : State n) : Conserves x (evolution hn hb hγ t x) :=
  fun _ hg => limit_invariant hn hb hγ ht x hg

end FengWangKac.Boltzmann
