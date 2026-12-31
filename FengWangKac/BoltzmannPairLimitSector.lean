import FengWangKac.BoltzmannPairLimitStatistic

/-! # Time-integrated two-particle tests on an invariant sector -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

theorem on_sector (hS : Sector S R) (hx : Band volume S d L x)
    (hex : ExchangeableDensity x) (hg : Stationary g c C a A)
    (hn : 2 ≤ n) (hw : W'.pair.Bounded B)
    (hJ : Test H M) (hk : W.pair.Bounded K) (hle : ∀ x, W x ≤ W' x)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    let X := fun r => (particleForm hn hw).flow r x
    let Y := fun r => mean (X r) (observable W H)
    IntervalIntegrable Y volume s t ∧
      (∫ r in s..t, Y r) ≤ normalizedEntropy (X s) (tensorDensity g) -
        normalizedEntropy (X t) (tensorDensity g) := by
  intro X Y
  obtain ⟨hi,he,_⟩ := hS.equilibrium_balance hx hex hg.equilibrium hg.density
    hg.measurable hg.bounds hn hw hs hst
  have ht := (hJ.observable hk).statistic hn
  let Φ := statistic (n := n) (observable W H)
  have hu (r) (hr : r ∈ Icc s t) := hS.flow_band hn hw hx (hs.trans hr.1)
  have hy : ContinuousOn Y (Icc s t) := by
    intro r hr
    have hl : Tendsto X (𝓝[Icc s t] r) (𝓝 (X r)) :=
      ((particleForm hn hw).continuous x).continuousWithinAt
    refine dominated_l2 hl (F := fun r V => X r V * Φ V) (f := fun V => X r V * Φ V)
      (ht.int ((integrableOn_const (C := L) hS.finite).integrable_indicator
        hS.measurable)).norm ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r' hr'
      exact (ht.int ((hu r' hr').integrable hS.measurable hS.finite)).1
    · filter_upwards [self_mem_nhdsWithin] with r' hr'
      filter_upwards [(hu r' hr').bounds,(hu r' hr').nonneg] with V hv hp
      change 0 ≤ X r' V at hp
      rw [norm_mul,norm_mul,Real.norm_of_nonneg hp]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hm : V ∈ S
      · rw [indicator_of_mem hm]
        exact (hv.1 hm).2.trans (le_abs_self _)
      rw [indicator_of_notMem hm]
      exact (hv.2 hm).le.trans (norm_nonneg _)
    exact fun _ _ => ae_of_all _ fun _ hh => hh.mul_const _
  have hj : IntervalIntegrable Y volume s t := hy.intervalIntegrable_of_Icc hst
  refine ⟨hj,?_⟩
  rw [he]
  apply intervalIntegral.integral_mono_on hst hj hi
  intro r hr
  have hb := hu r hr
  have hp (v) (hv : ‖v‖ ≤ R) :=
    log_bound (hg.bounds.floor_pos R) (show g v ∈ Icc (gaussianFloor c A R) C from
      ⟨hg.bounds.local_floor hv,hg.bounds.upper_const v⟩)
  exact dissipation_le hJ hk hn hle (hb.integrable hS.measurable hS.finite)
    hb.nonneg hg.equilibrium hg.density (hS.finite_production hw hg.density hp hb ⟨0,by omega⟩)

end Continuation.PairLimit
end FengWangKac.Boltzmann
