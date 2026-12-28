import FengWangKac.BoltzmannAppendixBendPrinciple

/-! # Uniform logarithmic regularity on stopped cutoff intervals for general data -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

open Regularized Regularized.Transport

theorem uniform_windows (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : C < B) (hT : 0 < T) (hd : 0 < d) :
    ∃ s ∈ Ioc (0:ℝ) (min d (min 1 (a/2))), ∃ c > 0, ∃ K > 0, ∃ L',
      UniformWindows b γ f hb.exponent.1 T B s c K s (L+1) L' := by
  obtain ⟨s,hs,c,hc,K,hK,hw⟩ := gaussian_windows b hγ hf hB hT hd
  have hh := le_min_iff.mp (le_min_iff.mp hs.2).2
  exact ⟨s,hs,c,hc,K,hK,hw.to_uniform hb hf hT.le ⟨hs.1,hh.1⟩
    (hh.2.trans (half_le_self hf.decay.le)) (slope_principle hb hγ _ _ _ _)
    (bend_principle hb hγ _ _ _ _)⟩

theorem datum_scheme (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : C < B) (hT : 0 < T) :
    ∃ c K s L', Scheme b γ f T B c K s (L+1) L' := by
  obtain ⟨s,hs,c,_,K,_,L',hw⟩ := uniform_windows hf hb hγ hB hT zero_lt_one
  exact ⟨c,K,s,L',hw.scheme hf hb.exponent.1 ⟨hs.1,hs.2.trans (min_le_left _ _)⟩⟩

theorem datum_stopped (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hB : C < B) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ u c K s L', u 0 = f ∧ LogSolution b γ u τ c K s (L+1) L' ∧
      (τ < T → Reaches (u τ) B) := by
  obtain ⟨c,K,s,L',hs⟩ := datum_scheme hf hb hγ hB hT
  obtain ⟨τ,ht,u,hi,hu,he⟩ := hs.stopped hb.folded hγ hT
    (fun v => (hf.upper v).trans (bell_cap hf.amplitude.le hf.decay.le v)) hB
  exact ⟨τ,ht,u,c,K,s,L',hi,hu,he⟩

end Appendix

end FengWangKac.Boltzmann
