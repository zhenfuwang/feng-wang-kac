import FengWangKac.BoltzmannAppendixJetBounds
import FengWangKac.BoltzmannAppendixDiagonal

/-! # Reduction of uniform regularity to two velocity-space contact estimates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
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
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

/-- The rough datum bound may justify differentiation but may not enter M. -/
def SlopePrinciple (b : Angular) (γ : ℝ) (hν : 0 < ν₀) (c C s A : ℝ) : Prop :=
  ∃ M ≥ 0, ∀ ε, ∀ he : 0 < ε, ∀ f : Velocity → ℝ, TwoGaussians f c C s A →
    ∀ C' L, Datum f C' s L → SlopeBound (tilted b (π/2) hν he) γ f C s M

/-- The second estimate may depend on an already uniform gradient bound. -/
def BendPrinciple (b : Angular) (γ : ℝ) (hν : 0 < ν₀) (c C s A : ℝ) : Prop :=
  ∀ K ≥ 0, ∃ M ≥ 0, ∀ ε, ∀ he : 0 < ε, ∀ f : Velocity → ℝ, TwoGaussians f c C s A →
    ∀ C' L, Datum f C' s L → SlopeCap f C s K →
    BendBound (tilted b (π/2) hν he) γ f C s M

theorem GaussianWindows.to_uniform (h : GaussianWindows b γ f T B s c C A)
    (hb : PowerAngles b β ν₀ (π/2) l D') (hf : Datum f C' a L) (hT : 0 ≤ T)
    (hs : s ∈ Ioc (0:ℝ) 1) (ha : s ≤ a)
    (hg : SlopePrinciple b γ hb.exponent.1 c C s A)
    (hh : BendPrinciple b γ hb.exponent.1 c C s A) :
    ∃ L', UniformWindows b γ f hb.exponent.1 T B s c C s A L' := by
  obtain ⟨δ₀,hδ,hu⟩ := h
  obtain ⟨M,hm,h₁⟩ := hg
  have hk := (jetStart_pos hs.1 (initialCost L)).le.trans (slopeBudget_lower hs.1 hm hT _)
  obtain ⟨N,hn,h₂⟩ := hh _ hk
  refine ⟨jetCost c C s A (bendBudget s (initialCost L) T M N),1,zero_lt_one,
    δ₀,hδ.1,fun ε he δ hd => ?_⟩
  have hc := hb.tilted_cutoff he.1
  have hfold := tilt_folded hb.folded hb.exponent.1 he.1 (π/2)
  have hdom : angleMeasure (tilted b (π/2) hb.exponent.1 he.1) ≤ angleMeasure b := by
    rw [tilted_angles]
    exact regularAngles_le hb.exponent.1 he.1 b (π/2)
  obtain ⟨u,t,hi,hw,hf'⟩ := hu _ hc hfold hdom _ hd
  have hj := initial_datum hf hs ha
    (show δ ∈ Icc (0:ℝ) (1/2) from ⟨hd.1.le,hd.2.trans (hδ.2.trans (min_le_left _ _))⟩)
  rw [← hi] at hj
  obtain ⟨C₀,L₀,hd₀⟩ := hw.orbit.rough
  exact ⟨u,t,hw.time.2,hi,hw.orbit.uniform_window hfold hw.time.2 hj hf' hm hn
    (fun r hr => h₁ ε he.1 (u r) (hf' r hr) C₀ L₀ (hd₀ r hr))
    (fun r hr => h₂ ε he.1 (u r) (hf' r hr) C₀ L₀ (hd₀ r hr)),hw.reaches⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
