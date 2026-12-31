import FengWangKac.BoltzmannHSLwqHierarchy

/-! # Compactness and limiting equations for logarithmically regular particle data -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

/-- Simultaneous strong compactness and BBGKY identification. Every subsequence
has a further subsequence converging in all fixed marginals in total variation,
locally uniformly in nonnegative time. Every such limit satisfies the full
noncutoff hierarchy, including product initial values and the initial per-label
Fisher bound. No limiting one-particle solution is prescribed here. -/
theorem compact (hf : LogSlice f₀ c C₀ a A₀ L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hψ : StrictMono ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U,
      Limit (particles hf hb.folded hγ) (ψ ∘ φ) U ∧
      Hierarchy b γ f₀ (√(Fisher.information f₀)) U := by
  have hz := chain hf hb hν hγ hg hd
  obtain ⟨φ,hφ,U,hu⟩ := hz.compact (LongTime.energy_int hf.density hf.bounds) hψ
  exact ⟨φ,hφ,U,hu,hu.hierarchy hz⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
