import FengWangKac.BoltzmannPairLimitSector
import FengWangKac.BoltzmannPairLimitLimit

/-! # Removing the total energy restriction in the dual dissipation bound -/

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

theorem below_le (h : ∀ x, W x ≤ W' x) (hu : R ≤ T) (z : Event) :
    W.below R z ≤ W'.below T z := by
  rw [Rate.below_eq,Rate.below_eq]
  split
  · next hz => rw [if_pos (hz.trans hu)]; exact h _
  split
  · exact W'.nonneg _
  exact le_rfl

theorem local_flow (hf : LogSlice f c C a A L) (hg : Stationary g d C' a' A')
    (hn : 2 ≤ n) (hw : W'.pair.Bounded B) (hx : LocalSolution W' f C a X)
    (hJ : Test H M) (hk : W.pair.Bounded K) (hle : ∀ x, W x ≤ W' x)
    (hs : 0 ≤ s) (hst : s ≤ t) (R : ℝ) :
    let J := observable (W.below R) H
    IntervalIntegrable (fun r => mean (X r) J) volume s t ∧
      (∫ r in s..t, mean (X r) J) ≤ normalizedEntropy (X s) (tensorDensity g) -
        normalizedEntropy (X t) (tensorDensity g) := by
  intro J
  have hd : (W.below R).pair.Bounded K := Rate.bounded_of_le hk (W.slice_le measurableSet_Iic)
  have hu := hJ.observable hd
  let Y := fun (m : ℕ) (r : ℝ) => mean (restrictEnergy m (X r)) J
  have ha : ∀ᶠ m : ℕ in atTop, IntervalIntegrable (Y m) volume s t ∧
      (∫ r in s..t, Y m r) ≤ normalizedEntropy (restrictEnergy m (X s)) (tensorDensity g) -
        normalizedEntropy (restrictEnergy m (X t)) (tensorDensity g) := by
    have hl : Tendsto (fun m : ℕ => pairCap m n) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const
        (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))).const_mul_atTop zero_lt_two
    filter_upwards [hl.eventually (eventually_ge_atTop R)] with m hm
    obtain ⟨_,_,hy⟩ := restrict_band hx.initial hf.density hf.bounds m
    have he {r : ℝ} (hr : 0 ≤ r) := hx.restrict_eq hf.bounds.decay (bounded_local hw) hn hr
    have hh := on_sector (lowEnergy_sector m n) hy (restrict_exchangeable hx.initial m)
      hg hn (bounded_local hw (pairCap m n)) hJ hd (below_le hle hm) hs hst
    have hy' : EqOn (Y m) (fun r => mean
        (((bounded_local hw).form hn (pairCap m n)).flow r (restrictEnergy m (X 0))) J)
        (uIcc s t) := by
      rw [uIcc_of_le hst]
      intro r hr
      exact congrArg (fun y : State n => mean y J) (he (hs.trans hr.1) m)
    rw [intervalIntegral.integral_congr hy',he hs m,he (hs.trans hst) m]
    exact ⟨hh.1.congr (fun _ hr => (hy' (uIoc_subset_uIcc hr)).symm),hh.2⟩
  obtain ⟨hi,hl⟩ := intervals (Y := Y) (X := fun r => mean (X r) J) hst
    (ha.mono fun _ hm => hm.1) (Eventually.of_forall fun m r hr =>
      mean_restricted hu hn (hx.law r (hs.trans hr.1.le)) m)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
      mean_limit hu hn (hx.law r (hs.trans hr.1.le)).integrable)
  have he (r) (hr : 0 ≤ r) := restrict_entropy_limit hn ((hx.law r hr).entropy_reference
    hf.bounds.upper_pos hf.bounds.decay hg.density hg.bounds).integrable
  exact ⟨hi,le_of_tendsto_of_tendsto hl ((he s hs).sub (he t (hs.trans hst)))
    (ha.mono fun _ hm => hm.2)⟩

end Continuation.PairLimit
end FengWangKac.Boltzmann
