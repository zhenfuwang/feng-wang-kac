import FengWangKac.BoltzmannRestartLog
import FengWangKac.BoltzmannRestartEvents

/-! # Uniform entropic chaos from positive-time independent-sample tails -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

open Partial Partial.Smoothing

/-- An estimate only on positive-time windows. No control uniform in the left
endpoint is required. The statistic is computed under the product law. -/
def Criterion (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ s T : ℝ, 0 < s → s < T → ∃ J, Tails (full b γ) u s T logSize J

theorem chaos_from_starts (h : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : ∀ᵐ T ∂volume.restrict (Ioi (0:ℝ)), ∃ s ∈ Ioc 0 T, Solvable b γ f s ∧
      ∃ J, Tails (full b γ) (version P φ) s T logSize J) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  apply (PairLimit.iff_empirical h hf hb hγ).mpr
  filter_upwards [he] with T hT
  obtain ⟨s,hs,hs',J,hJ⟩ := hT
  have hv := version_limit h
  have hp := fun t ht => version_density h (t := t) ht
  have hd := initial_budget h hf.slice hb hs.1.le hs'
  have hh := empirical hv hf.slice hp hs.1.le hs.2 hJ logSize_grows logSize_small hd
  exact PairLimit.empirical_congr (version_eq h (hs.1.le.trans hs.2)) hh

/-- The short classical interval absorbs the possible singular behavior at
zero. The comparison beyond that interval requires only a positive tail. -/
theorem chaos (h : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : Criterion b γ (version P φ)) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  apply chaos_from_starts h hf hb hγ
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  have ht : 0 < T := hT
  obtain ⟨s,hs,q,c',K,r,B,hi,hq,_⟩ := datum_stopped hf hb hγ (lt_add_one C) (half_pos ht)
  have hst := hs.2.trans_lt (half_lt_self ht)
  exact ⟨s,⟨hs.1,hst.le⟩,⟨q,c',K,r,L+1,B,hi,hq⟩,he s T hs.1 hst⟩

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
