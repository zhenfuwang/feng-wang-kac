import FengWangKac.BoltzmannVerySoftInitialInverse
import FengWangKac.BoltzmannLongTheorem

/-! # From bounded classical evolution to logarithmic control and conservation on every compact interval -/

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

open Appendix

/-- Bounds may depend on the finite horizon. Derivative decay in the
classical equation is only required on strips away from time zero. -/
def GlobalClassical (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ T > 0, Appendix.Classical b γ u T ∧ ∃ B, ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ B

theorem GlobalClassical.estimates (hu : GlobalClassical b γ u) (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (ht : 0 ≤ T) :
    ∃ c K s M, LogSolution b γ u T c K s (L+1) M := by
  obtain ⟨hq,B,hB⟩ := hu (T+1) (by positivity)
  obtain ⟨c,K,s,M,h⟩ := classical_reference hf hb hγ (by positivity) hq hB
  exact ⟨c,K,s,M,restrict_solution h ⟨ht,(lt_add_one _).le⟩⟩

theorem GlobalClassical.regular (hu : GlobalClassical b γ u) (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) : Regular b γ u := by
  intro T ht
  obtain ⟨c,K,s,M,h⟩ := hu.estimates hf hb hγ ht
  exact ⟨c,K,s,L+1,M,h⟩

theorem GlobalClassical.unique (hu : GlobalClassical b γ u) (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hq : ∀ T > 0, Interior b γ q T) (hi : q 0 = u 0) :
    EqOn q u (Ici 0) := by
  intro t ht
  have ht' := mem_Ici.mp ht
  obtain ⟨_,_,_,_,h⟩ := hu.estimates hf hb hγ (show 0 ≤ t+1 by positivity)
  exact compare_regular (hq _ (by positivity)) h hb.folded hγ hi ⟨ht',(lt_add_one _).le⟩

end LongTime

end FengWangKac.Boltzmann
