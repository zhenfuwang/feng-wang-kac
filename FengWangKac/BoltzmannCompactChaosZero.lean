import FengWangKac.BoltzmannCompactChaosJoint
import FengWangKac.BoltzmannTerminalAlternative

/-! # Joint convergence at the initial time and compactness in time -/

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

theorem joint (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hd : DenseTimes (particles hf.slice hb.folded hγ) (version P φ))
    (hT : 0 ≤ T) (ht : ∀ n, 0 ≤ times n) (hl : Tendsto times atTop (𝓝 T))
    (hi : Tendsto idx atTop atTop) (hε : 0 < ε) :
    ∀ᶠ n in atTop, entropyAt (particles hf.slice hb.folded hγ) (version P φ) (idx n) (times n) < ε := by
  rcases hT.eq_or_lt with h|h
  · subst T
    obtain ⟨τ,hτ,q,_,_,_,_,hi',hq,_⟩ := datum_stopped hf hb hγ (lt_add_one C) zero_lt_one
    have hs : Solvable b γ f τ := ⟨q,_,_,_,_,_,hi',hq⟩
    obtain ⟨K,_,he⟩ := finite_before hP hf.slice hb hγ hs
    filter_upwards [hi.eventually (eventually_ge_atTop 2),hl.eventually (gt_mem_nhds hτ.1),
      ((log_vanish K).comp hi).eventually (gt_mem_nhds hε)] with n hn ht' hn'
    exact ((he (idx n) hn).pointwise _ ⟨ht n,ht'.le⟩).trans_lt hn'
  exact joint_pos hP hf hb.folded hγ hd h ht hl hi hε

theorem compact_small (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hd : DenseTimes (particles hf.slice hb.folded hγ) (version P φ))
    (T : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, entropyAt (particles hf.slice hb.folded hγ) (version P φ) n t ≤ ε := by
  by_contra he
  obtain ⟨idx,hi,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp he)
  push_neg at hbad
  choose times ht hh using hbad
  obtain ⟨s,hs,ψ,hψ,hl⟩ := isCompact_Icc.tendsto_subseq ht
  obtain ⟨n,hn⟩ := (joint hP hf hb hγ hd hs.1 (times := times ∘ ψ)
    (fun n => (ht (ψ n)).1) hl (hi.tendsto_atTop.comp hψ.tendsto_atTop) hε).exists
  exact (hh (ψ n)).not_ge hn.le

end Continuation.CompactChaos
end FengWangKac.Boltzmann
