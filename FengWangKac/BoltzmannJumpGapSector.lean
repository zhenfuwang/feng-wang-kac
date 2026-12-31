import FengWangKac.BoltzmannJumpGapObservable

/-! # Integrated collision discrepancy on a bounded invariant energy sector -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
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

theorem sector_penalty (hS : Sector S R) (hx : Band volume S d L x)
    (hm : (∫ V,x V) ≤ 1) (hex : ExchangeableDensity x) (hg : Stationary g c C a A)
    (hn : 2 ≤ n) (hw : W'.pair.Bounded B) (h : i ≠ j)
    (hk : W.pair.Bounded K) (hle : ∀ x, W x ≤ W' x)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    let X := fun r => (particleForm hn hw).flow r x
    let Y := fun r => penalty W h K (X r)
    IntervalIntegrable Y volume s t ∧
      (∫ r in s..t, Y r) ≤ normalizedEntropy (X s) (tensorDensity g) -
        normalizedEntropy (X t) (tensorDensity g) := by
  intro X Y
  obtain ⟨hi,he,_⟩ := hS.equilibrium_balance hx hex hg.equilibrium hg.density
    hg.measurable hg.bounds hn hw hs hst
  have hu (r) (hr : r ∈ Icc s t) := hS.flow_band hn hw hx (hs.trans hr.1)
  have hy : ContinuousOn Y (Icc s t) := by
    intro r hr
    have hl : Tendsto X (𝓝[Icc s t] r) (𝓝 (X r)) :=
      ((particleForm hn hw).continuous x).continuousWithinAt
    have ht : ∀ᶠ r' in 𝓝[Icc s t] r, Band volume S d L (X r') :=
      by filter_upwards [self_mem_nhdsWithin] with r' hr'; exact hu r' hr'
    exact penalty_limit hk h ((hu r hr).integrable hS.measurable hS.finite)
      (ht.mono fun _ h' => h'.integrable hS.measurable hS.finite)
      (sector_L1 hS (hu r hr) hl ht)
  have hj : IntervalIntegrable Y volume s t := hy.intervalIntegrable_of_Icc hst
  refine ⟨hj,?_⟩
  rw [he]
  apply intervalIntegral.integral_mono_on hst hj hi
  intro r hr
  have hb := hu r hr
  have hp (v) (hv : ‖v‖ ≤ R) :=
    log_bound (hg.bounds.floor_pos R) (show g v ∈ Icc (gaussianFloor c A R) C from
      ⟨hg.bounds.local_floor hv,hg.bounds.upper_const v⟩)
  exact penalty_cost hk hle h (hb.integrable hS.measurable hS.finite) hb.nonneg
    ((hS.flow_mass hn hw hx (hs.trans hr.1)).trans_le hm) hg.equilibrium hg.density hn
    (flow_exchangeable hn hw (hs.trans hr.1) hex) (hS.finite_production hw hg.density hp hb i)

theorem retained_penalty (hk : W.pair.Bounded K) (h : i ≠ j)
    (hx : ParticleLaw f C a x) (R : ℝ) :
    ‖penalty W h K (restrictEnergy R x)‖ ≤ (2*K)^2 / (8*(1+K)) := by
  have hi := hx.integrable.indicator (lowEnergy_sector R n).measurable
  have he := restrictEnergy_ae R x
  have hp := hx.bounds.mono fun _ hv => hv.1
  refine penalty_bound hk h (hi.congr he.symm) ?_ ?_
  · filter_upwards [he,hp] with V hv hv'
    by_cases h : V ∈ lowEnergy R n <;> simp [hv,h,hv']
  rw [integral_congr_ae he]
  refine (integral_mono_ae hi hx.integrable ?_).trans_eq hx.mass
  filter_upwards [hp] with V hv
  by_cases h : V ∈ lowEnergy R n <;> simp [h,hv]

theorem retained_convergence (hk : W.pair.Bounded K) (h : i ≠ j)
    (hn : 2 ≤ n) (hi : Integrable x) :
    Tendsto (fun m : ℕ => penalty W h K (restrictEnergy m x)) atTop (𝓝 (penalty W h K x)) := by
  refine penalty_limit (V := fun m : ℕ => ⇑(restrictEnergy m x)) hk h hi
    (Eventually.of_forall fun m => (hi.indicator (lowEnergy_sector m n).measurable).congr
      (restrictEnergy_ae m x).symm) ?_
  have ht := tendsto_const_nhds (x := ∫ V, |x V|) |>.sub (retained_limit hn hi.abs)
  rw [sub_self] at ht
  refine ht.congr fun m => ?_
  rw [retained,← integral_sub hi.abs (hi.abs.indicator (lowEnergy_sector m n).measurable)]
  refine integral_congr_ae ?_
  filter_upwards [restrictEnergy_ae m x] with V hv
  by_cases h : V ∈ lowEnergy m n <;> simp [hv,h]

end Late
end FengWangKac.Boltzmann
