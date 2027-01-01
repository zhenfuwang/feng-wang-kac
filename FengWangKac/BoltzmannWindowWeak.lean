import FengWangKac.BoltzmannWindowUniform

/-! # Narrow two-particle convergence suffices on the open interval -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.CompactChaos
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

variable {idx : ℕ → ℕ}

namespace Window

open PairLimit

theorem iff_weak_pair (hP : P.Limit φ u) (hf : Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : 0 < s) (ht : s < t)
    (hp : Point (particles hf.slice hb hγ) u s) :
    Chaos (particles hf.slice hb hγ) u s t ↔ ∀ᵐ r ∂volume.restrict (Ioo s t),
      WeakPairConvergence (particles hf.slice hb hγ) u r := by
  rw [iff_pair hP hf hb hγ hs ht hp]
  constructor
  · intro h
    filter_upwards [h,ae_restrict_mem measurableSet_Ioo] with r hr hr'
    exact (hr.congr (version_eq hP (hs.le.trans hr'.1.le))).weak
  intro h
  filter_upwards [h,ae_restrict_mem measurableSet_Ioo] with r hr hr'
  have h₀ := hs.le.trans hr'.1.le
  exact (hr.upgrade (hP.density _ h₀) hf.slice.bounds.upper_pos hf.slice.bounds.decay
    (fun _ hn => law hf.slice hb hγ hn h₀)).congr (version_eq hP h₀).symm

end Window
end Continuation.CompactChaos
end FengWangKac.Boltzmann
