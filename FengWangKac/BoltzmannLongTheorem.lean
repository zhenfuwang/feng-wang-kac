import FengWangKac.BoltzmannLongNormalizedAverage
import FengWangKac.BoltzmannCubicRate

/-! # Uniform-in-time entropic chaos and both finite-time rates for very soft potentials -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

/-- Two complementary estimates for a single particle flow on every compact interval. -/
def CompactRates (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ T, 0 ≤ T → ∃ K > 0, ∀ n, 2 ≤ n →
    FiniteRate (Z n) u (min T ((n:ℝ)^((-5:ℝ)/6))) (K*(1+log (n:ℝ))^3/n) ∧
    FiniteRate (Z n) u T (K*(1+log (n:ℝ))^4/n)

theorem compact_rates (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) :
    CompactRates (particles hf hb.folded hγ) u := by
  intro T ht
  obtain ⟨_,_,_,_,_,h⟩ := hu T ht
  obtain ⟨K,hK,h'⟩ := h.two_time_scales hγ hb
  refine ⟨K,hK,fun n hn => ?_⟩
  rw [particles,dif_pos hn,funext (hf.datum.solution_independent h.initial.datum hn
    hb.folded hγ.nonpos)]
  exact (h' hn).2

/-- The two one-particle inputs in Section 16 are Fisher monotonicity
and the normalized averaging theorem. -/
theorem uniform_in_time (hu : Regular b γ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hi : FisherMonotone u) (ha : AveragingTheorem) :
    Relaxes u (equilibriumDensity (u 0)) ∧ UniformFloor u ∧
    ∃ C a, 0 < C ∧ 0 < a ∧ ∃ Z : ∀ n, ℝ → State n,
      (∀ n, 2 ≤ n → WeakMaster b γ (u 0) C a (fun t => Z n t)) ∧
      CompactRates Z u ∧ UniformChaos Z u := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice le_rfl
  obtain ⟨_,hB⟩ := hi.cubic hu
  have hτ := heat_pos hf
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hτ (bulk (u 0))
  have hr := continuum_relaxation hu hb hγ hτ (conserved hu hb.folded hγ) hB
    (averaged_equilibrium ha hu hb hγ)
  have hl := Spread.uniform_floor hu hb hγ hB hg hr
  obtain ⟨hw,hc⟩ := transfer hu hf hb hγ hg hr hl
  exact ⟨hr,hl,_,_,hf.bounds.upper_pos,hf.bounds.decay,_,hw,compact_rates hu hf hb hγ,hc⟩

end LongTime

end FengWangKac.Boltzmann
