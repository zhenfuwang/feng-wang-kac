import FengWangKac.BoltzmannAppendixWindows

/-! # Very soft potentials with general logarithmically regular initial densities -/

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

/-- The local solution is conservative and unique even among interior paths
with only an L¹ trace at zero. The input horizon can be arbitrarily small. -/
theorem local_conservative (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ u c K s L', u 0 = f ∧ LogSolution b γ u τ c K s (L+1) L' ∧
      (∀ t ∈ Icc 0 τ, SameMoments (u t) f) ∧
      (∀ q : ℝ → Velocity → ℝ, q 0 = f → Interior b γ q τ → EqOn q u (Icc 0 τ)) := by
  obtain ⟨c,K,s,L',hs⟩ := datum_scheme hf hb hγ (lt_add_one C) hT
  obtain ⟨τ,ht,u,hi,hu,hm,he⟩ := hs.conservative hb.folded hγ hT
    (fun v => (hf.upper v).trans (bell_cap hf.amplitude.le hf.decay.le v)) (lt_add_one C)
  exact ⟨τ,ht,u,c,K,s,L',hi,hu,hm,he⟩

/-- Uniform logarithmic estimates extend across the initial trace of any
bounded classical solution on the whole of its given interval. -/
theorem classical_reference (hf : Datum (u 0) C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hT : 0 < T) (hu : Classical b γ u T)
    (hU : ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ U) :
    ∃ c K s L', LogSolution b γ u T c K s (L+1) L' := by
  have hc := (le_max_left C U).trans_lt (lt_add_one (max C U))
  have hb' := (le_max_right C U).trans_lt (lt_add_one (max C U))
  obtain ⟨c,K,s,L',hs⟩ := datum_scheme hf hb hγ hc hT
  exact ⟨c,K,s,L',hs.continuation hb.folded hγ hT hu hU hb'⟩

end Appendix

end FengWangKac.Boltzmann
