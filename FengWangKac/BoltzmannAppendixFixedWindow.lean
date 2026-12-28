import FengWangKac.BoltzmannAppendixFixedGaussian
import FengWangKac.BoltzmannAppendixBendPrinciple

/-! # Uniform logarithmic estimates on the common interval for prescribed Gaussian exponents -/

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

open Transport

theorem CommonOrbits.windows (h : CommonOrbits b γ f T c C s A)
    (hb : PowerAngles b β ν₀ (π/2) l D') (hγ : VerySoft γ)
    (hf : Datum f C' a L) (hT : 0 ≤ T) (hs : 0 < s) (ha : s ≤ a) :
    ∃ L', ∀ ε, ∀ he : 0 < ε, ∀ δ ∈ Ioc (0:ℝ) (1/2),
      ∃ u, u 0 = approximation f s δ ∧
        Window (full (tilted b (π/2) hb.exponent.1 he) γ) u T c C s A L' := by
  obtain ⟨C₀,L₀,hi⟩ := fixed_initial_datum hf hs ha
  obtain ⟨M,hm,h₁⟩ := slope_principle hb hγ c C s A
  have hk := (jetStart_pos hs L₀).le.trans (slopeBudget_lower hs hm hT _)
  obtain ⟨N,hn,h₂⟩ := bend_principle hb hγ c C s A _ hk
  refine ⟨jetCost c C s A (bendBudget s L₀ T M N),fun ε he δ hd => ?_⟩
  have hc := hb.tilted_cutoff he
  have hfold := tilt_folded hb.folded hb.exponent.1 he (π/2)
  have hdom : angleMeasure (tilted b (π/2) hb.exponent.1 he) ≤ angleMeasure b := by
    rw [tilted_angles]
    exact regularAngles_le hb.exponent.1 he b (π/2)
  obtain ⟨u,hu,ho,hg⟩ := h _ hc hfold hdom _ hd
  have hj := hi δ ⟨hd.1.le,by linarith only [hd.2]⟩
  rw [← hu] at hj
  obtain ⟨K',L',hr⟩ := ho.rough
  exact ⟨u,hu,ho.uniform_window hfold le_rfl hj hg hm hn
    (fun r ht => h₁ ε he (u r) (hg r ht) K' L' (hr r ht))
    (fun r ht => h₂ ε he (u r) (hg r ht) K' L' (hr r ht))⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
