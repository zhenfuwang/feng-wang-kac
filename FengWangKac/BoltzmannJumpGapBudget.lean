import FengWangKac.BoltzmannJumpGapFull
import FengWangKac.BoltzmannHSLuBound

/-! # An integrated discrepancy bound independent of particle number and elapsed time -/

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

theorem all_time_penalty (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hn : 2 ≤ n) (h : i ≠ j)
    (hk : W.pair.Bounded K)
    (hle : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z, W z ≤ cutoff b γ ε z)
    (R : ℝ) (ht : 0 ≤ t) :
    Expected (volume.restrict (Ioc 0 t))
      (fun s => penalty (W.below R) h K (particles hf hb hγ n s)) (Action.cost f) := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary one_pos 0
  obtain ⟨hi,he⟩ := physical_penalty hf hg hb hγ hn h hk hle R le_rfl ht
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hi,?_⟩
  rw [← intervalIntegral.integral_of_le ht]
  refine he.trans ((sub_le_self _ (hg.finite hf hb hγ hn ht).entropy_nonneg).trans_eq ?_)
  rw [stationaryAt,particles,dif_pos hn,normalizedEntropy_congr_left
    ((hf.datum.solution_zero hn hb hγ.nonpos).trans (hf.datum.initial_ae n).symm)]
  exact Action.initial_cost hf hn hk

theorem integrated_square (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hn : 2 ≤ n) (h : i ≠ j)
    (hk : W.pair.Bounded K)
    (hle : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z, W z ≤ cutoff b γ ε z)
    (R : ℝ) (ht : 0 ≤ t) :
    Expected (volume.restrict (Ioc 0 t))
      (fun s => swing (W.below R) h (particles hf hb hγ n s)^2) (8*(1+K)*Action.cost f) := by
  have hK := hk.nonneg
  have hp : 0 < 8*(1+K) := by positivity
  simpa only [penalty,mul_div_cancel₀ _ hp.ne'] using
    (all_time_penalty hf hb hγ hn h hk hle R ht).scale hp.le

end Late
end FengWangKac.Boltzmann
