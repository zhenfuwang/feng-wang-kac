import FengWangKac.BoltzmannSamplingPair

/-! # Two-particle factorization propagates from a single regular sample -/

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

theorem weak_factors (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 ≤ s) (hp : WeakPairConvergence (particles hf.slice hb.folded hγ) u₀ s) :
    Factors (particles hf.slice hb.folded hγ) u₀ s := by
  intro φ U hu
  have hz := chain hf.slice hb hν hγ hg hd
  exact pair_eq hu hz hs (hl.density s hs)
    (hp.upgrade (hl.density s hs) hf.slice.bounds.upper_pos hf.slice.bounds.decay
      (fun n hn => LongTime.law hf.slice hb.folded hγ hn hs))

theorem mixture_zero (hl : S.Limit σ u₀) (hb : First b) (hs : 0 ≤ s)
    (B : Mixture b γ f I U) (he : U 2 s =ᵐ[volume] tensorDensity (u₀ s)) :
    mixtureGap B u₀ s = 0 := by
  refine total_zero_of_tensor (B.mix s) (hl.density s hs) ?_
  simp only [TwoMoments,max_eq_right hs]
  have hv := tensor_hierarchy hl hb
  refine ⟨equality (B.hier.law 1 s hs).integrable (hv.law 1 s hs).integrable ?_,he⟩
  intro P hm hp
  let ι := Fin.castLEEmb (by decide : 1 ≤ 2)
  exact (B.hier.consistent ι s hs P hm hp).symm.trans
    ((expect_congr he (fun V => P (V ∘ ι))).trans (hv.consistent ι s hs P hm hp))

theorem propagate (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 < s) (ht : s ≤ t) (hr : Icc s t ⊆ smoothTimes u₀)
    (hp : Factors (particles hf.slice hb.folded hγ) u₀ s) :
    Factors (particles hf.slice hb.folded hγ) u₀ t := by
  intro φ U hu
  have hz := chain hf.slice hb hν hγ hg hd
  obtain ⟨B⟩ := build_mixture (hu.hierarchy hz) (first_of_power hb hν)
    S.soft S.base (fun _ hc => hc.deFinetti)
  have he := mixture_zero hl (first_of_power hb hν) hs.le B (hp φ U hu)
  have hc := Spatial.compact_control hl hb hν hs ht hr
  exact B.factor hl (hs.le.trans ht) (B.agree hl hs.le ht hc he) 2

end Sampling
end Renewal
end FengWangKac.Boltzmann
