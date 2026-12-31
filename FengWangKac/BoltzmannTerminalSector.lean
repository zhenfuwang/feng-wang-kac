import FengWangKac.BoltzmannTerminalFlux

/-! # A time modulus for the entropy on each invariant energy set -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}

theorem on_sector (hg : RegularSlice g a' m L') (hb : b.Folded)
    (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z) (hk : W.pair.Bounded K)
    (hn : 2 ≤ n) (hS : Sector S R) (hR : 0 ≤ R) (hx : Band volume S d M x)
    (hm : (∫ V, x V) ≤ 1) (he : ExchangeableDensity x) (hs : 0 ≤ s) (hst : s ≤ t) :
    let Y := fun r => (particleForm hn hk).flow r x
    normalizedEntropy (Y t) (tensorDensity g) ≤ normalizedEntropy (Y s) (tensorDensity g) +
      (t - s) * (gainConstant m L' b.betaTwo / 2) := by
  intro Y
  let k : Fin n := ⟨0,by omega⟩
  obtain ⟨hi,hi'⟩ := hS.entropy_balance hn hk (fixed_reference hg (hs.trans hst) hR)
    hx he le_rfl k hs hst le_rfl
  simp only [zero_div] at hi hi'
  have hh (r : ℝ) (hr : r ∈ Icc s t) :=
    fixed_rate hg hb hγ hw hk hn hS (hS.flow_band hn hk hx (hs.trans hr.1))
      ((hS.flow_mass hn hk hx (hs.trans hr.1)).trans_le hm) k
  have hv := intervalIntegral.integral_mono_on hst hi intervalIntegrable_const hh
  rw [hi',intervalIntegral.integral_const,smul_eq_mul] at hv
  exact sub_le_iff_le_add'.mp hv

theorem restricted_mass (hx : ⇑x =ᵐ[volume] tensorDensity f) (hf : PositiveDensity f) (K : ℝ) :
    (∫ V, restrictEnergy K x V) ≤ 1 := by
  rw [integral_congr_ae (restrict_product hx K)]
  have hi : Integrable (tensorDensity f : Configuration n → ℝ) :=
    tensorDensity_integrable hf.integrable
  refine (integral_mono (hi.indicator (lowEnergy_sector K n).measurable) hi ?_).trans_eq
    (tensorDensity_mass_one hf.mass)
  intro V
  by_cases hv : V ∈ lowEnergy K n
  · rw [indicator_of_mem hv]
  rw [indicator_of_notMem hv]
  exact (tensorDensity_pos hf.pos V).le

theorem bounded_rate (hg : RegularSlice g a' m L') (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z)
    (hk : W.pair.Bounded K) (hn : 2 ≤ n) (hx : LocalSolution W f C a X)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    normalizedEntropy (X t) (tensorDensity g) ≤ normalizedEntropy (X s) (tensorDensity g) +
      (t - s) * (gainConstant m L' b.betaTwo / 2) := by
  have hm (r) (hr : 0 ≤ r) := ((hx.law r hr).entropy_reference
    hf.bounds.upper_pos hf.bounds.decay hg.density hg.bounds).integrable
  refine le_of_tendsto_of_tendsto (restrict_entropy_limit hn (hm t (hs.trans hst)))
    ((restrict_entropy_limit hn (hm s hs)).add_const _) (Eventually.of_forall ?_)
  intro N
  dsimp only
  obtain ⟨_,_,hy⟩ := restrict_band hx.initial hf.density hf.bounds N
  rw [hx.restrict_eq hf.bounds.decay (bounded_local hk) hn (hs.trans hst),
    hx.restrict_eq hf.bounds.decay (bounded_local hk) hn hs]
  exact on_sector hg hb hγ (fun z => (W.slice_le measurableSet_Iic z).trans (hw z))
    (bounded_local hk (pairCap N n)) hn (lowEnergy_sector N n) (sqrt_nonneg _) hy
    (restricted_mass hx.initial hf.density N) (restrict_exchangeable hx.initial N) hs hst

end Continuation.Terminal
end FengWangKac.Boltzmann
