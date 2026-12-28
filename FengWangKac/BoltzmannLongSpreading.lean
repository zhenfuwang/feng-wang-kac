import FengWangKac.BoltzmannSpreadFloor

/-! # Uniform entropy propagation from one-particle relaxation and the cubic bound -/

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

theorem chaos_of_relaxation {l' D' : ℝ} (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Stationary g d M l' D') (hB : CubicBound u B) (hr : Relaxes u g) :
    let Z := particles hf hb.folded hγ
    (∀ n, 2 ≤ n → WeakMaster b γ (u 0) C a (fun t => Z n t)) ∧ UniformChaos Z u :=
  transfer hu hf hb hγ hg hr (Spread.uniform_floor hu hb hγ hB hg hr)

theorem chaos_of_averages (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hτ : 0 < τ)
    (hs : Conserved u (thermal τ w)) (hB : CubicBound u B)
    (ha : Averaged u (thermal τ w)) :
    let Z := particles hf hb.folded hγ
    (∀ n, 2 ≤ n → WeakMaster b γ (u 0) C a (fun t => Z n t)) ∧ UniformChaos Z u := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hτ w
  exact chaos_of_relaxation hu hf hb hγ hg hB (continuum_relaxation hu hb hγ hτ hs hB ha)

end LongTime

end FengWangKac.Boltzmann
