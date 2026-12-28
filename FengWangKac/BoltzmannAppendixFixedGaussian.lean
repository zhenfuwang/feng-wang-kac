import FengWangKac.BoltzmannAppendixFixedTime
import FengWangKac.BoltzmannAppendixGaussianData

/-! # Preserving the initial lower Gaussian and any narrower upper margin for short times -/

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

def CommonOrbits (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (T c C s A : ℝ) : Prop :=
  ∀ b' : Angular, b'.Cutoff → b'.Folded → angleMeasure b' ≤ angleMeasure b →
    ∀ δ ∈ Ioc (0:ℝ) (1/2), ∃ u, u 0 = approximation f s δ ∧ Orbit b' γ u T s ∧
      ∀ r ∈ Icc (0:ℝ) T, TwoGaussians (u r) c C s A

/-- Both the upper exponent and the lower exponent are specified before the
interval is chosen. The common endpoint is independent of both regularizations. -/
theorem fixed_gaussians (b : Angular) (hγ : VerySoft γ) (hf : Datum f C a L)
    (hg : TwoGaussians f c C a A) (hs : 0 < s) (ha : s < a) (hT : 0 < T) :
    ∃ t ∈ Ioc (0:ℝ) T, ∃ c' K, CommonOrbits b γ f t c' K s A := by
  obtain ⟨M,hm,h⟩ := fixed_ready hf hs ha
  obtain ⟨t,ht,he⟩ := fixed_time b γ s hm hT
  refine ⟨t,ht,amplitude (c/2) (Decay.loss b γ (2*M) A + 1) t,2*M,
    fun b' hb' hfold hdom δ hd => ?_⟩
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨hd.1,by linarith only [hd.2]⟩
  obtain ⟨K,hk⟩ := guard_mixture hf hs.le ha δ
  have hp := mix_density hf.density (tail_density hs.le) (Ioc_subset_Icc_self hδ)
  obtain ⟨u,hu,ho,hw⟩ := (h δ hδ).fixed_orbit hb' hfold hdom hγ hp hs hk hm ht.1 he
  have hstop : Stopped b' γ u t t s (2*M) (2*M) :=
    ⟨⟨ht.1,le_rfl⟩,ho,fun r hr => ho.physical_cap hr (hw r hr).1,hw,
      fun hlt => (lt_irrefl _ hlt).elim⟩
  have hl : ∀ v, bell (c/2) A v ≤ u 0 v := by
    rw [hu]
    exact mix_lower hg (tail_density hs.le) (Ioc_subset_Icc_self hd)
  exact ⟨u,hu,ho,fun _ hr =>
    hstop.gaussians hfold hdom (half_pos hg.lower_pos) hg.exponent hl hr⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
