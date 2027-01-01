import FengWangKac.BoltzmannSamplingCriterion
import FengWangKac.BoltzmannSharpGapRegular

/-! # Uniform entropic chaos from finite sets of fixed-time pair tests -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Renewal
open EntropySupport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Transport Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}
variable {x₂ y₂ z₂ : State n} {V : Configuration n} {D₁ : Set (Configuration n)}
variable {F₂ G₂ H₂ : Configuration n → ℝ} {E₀ : Set Velocity}
variable {ℓ : ℝ} {ξ : Velocity → ℝ}
variable {q N x y z ξ₁ : ℝ}
variable {v₃ : ℝ → Velocity → ℝ}
open Continuation.Partial.Smoothing
open Continuation.Partial PairLimit
namespace Sampling
variable {O : Set ℝ} {V₀ : ℝ → Prop}

open SharpPeak.Gaps

/-- It suffices to pass the tests at an unbounded subsequence of scales.
Each convergence assertion concerns a fixed time as particle number tends to infinity. -/
theorem discrete (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    {F : ℕ → Finset ℝ} (he : ∀ n, RightNet (singular u₀) (stepSize 1 n) (F n)) :
    UniformChaos (particles hf.slice hb.folded hγ) u₀ ↔
      ∃ᶠ n in atTop, ∀ t ∈ F n, WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ t := by
  constructor
  · intro hc
    refine Frequently.of_forall fun n t ht => at_time hl hf hb hν hγ hg hd hc ?_
    obtain ⟨s,hs,hr⟩ := (he n).2 t ht
    exact (hs.1.trans hr.1).le
  intro ha
  apply (iff_samples hl hf hb hν hγ hg hd).mpr
  intro s hs δ hδ
  have hx : Tendsto (fun n => 7*stepSize 1 n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (stepSize_limit 1).const_mul 7
  obtain ⟨n,hn,h⟩ := (ha.and_eventually (hx.eventually (gt_mem_nhds hδ))).exists
  obtain ⟨t,ht,h'⟩ := (he n).1 s hs
  exact ⟨t,⟨h'.1,h'.2.trans (add_le_add le_rfl (le_of_lt h))⟩,hn t ht⟩

/-- Sampling from any prescribed dense set of positive times is possible,
even if there is no null-set theorem for the singular times. -/
theorem dense (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (ho : ∀ s t : ℝ, 0 < s → s < t → ∃ x ∈ Ioo s t, x ∈ O) :
    ∃ F, Schedule (singular u₀) O F ∧
    (UniformChaos (particles hf.slice hb.folded hγ) u₀ ↔
      ∃ᶠ n in atTop, ∀ t ∈ F n, WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ t) := by
  obtain ⟨F,h⟩ := schedule (TailRegularity.compact hl hb hc.le) (fun _ ht => ht.1) ho
  exact ⟨F,h,discrete hl hf hb hν hγ hg hd h.net⟩

theorem regular (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (he : -2 ≤ γ+2*ν₀) :
    ∃ F, Schedule (singular u₀) (smoothTimes u₀) F ∧
    Tendsto (fun n => ((F n).card : ℝ)*(stepSize 1 n)^((-2-γ-ν₀)/ν₀)) atTop (𝓝 0) ∧
    (UniformChaos (particles hf.slice hb.folded hγ) u₀ ↔
      ∃ᶠ n in atTop, ∀ t ∈ F n, WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ t) := by
  obtain ⟨F,h,ht⟩ := SharpPeak.Gaps.sparse hl hb hc he
  exact ⟨F,h,ht,discrete hl hf hb hν hγ hg hd h.net⟩

end Sampling
end Renewal
end FengWangKac.Boltzmann
