import FengWangKac.BoltzmannStabilityApproximation
import FengWangKac.BoltzmannHSLjContinuity
import FengWangKac.BoltzmannHSUdClassical
import FengWangKac.BoltzmannVerySoftRates

/-! # Openness of finite-horizon regularity with respect to the kinetic exponent and the datum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Stability

variable {γ₀ γ₁ γ₂ : ℝ}

/-- Full finite-interval conclusions, including the spatially classical
solution on positive times, for all sufficiently small perturbations. -/
theorem neighborhood (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ₁ : VerySoft γ₁) (hq : LogSolution b γ₁ q T c B a A L) (hT : 0 < T)
    (hU : 0 < U) (hε : 0 < ε) :
    ∃ δ > 0, ∃ V > 0, ∀ᶠ γ in 𝓝[Ioc (-3:ℝ) (-2)] γ₁,
      ∀ ⦃C' a' L' : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C' a' L' → C' ≤ U →
      velocityL1 f (q 0) ≤ δ →
      ∃ u c' K s M, u 0 = f ∧ LogSolution b γ u T c' K s (L'+1) M ∧
        Classical b γ u T ∧ VerySoftRates b γ u T K s (L'+1) ∧
        ∀ t ∈ Icc 0 T, velocityL1 (u t) (q t) ≤ ε ∧ ∀ v, u t v ≤ V := by
  obtain ⟨γ₀,h₀,h₁⟩ := exists_between hγ₁.1
  have hγ₀ : VerySoft γ₀ := ⟨h₀,h₁.le.trans hγ₁.2⟩
  obtain ⟨δ,hδ,hr⟩ := of_residual hb hγ₀ hγ₁ hq hT hU hε
  refine ⟨δ,hδ,2*(exp (rate b γ₀ B*T)*U),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h₁),
    exponent_continuity hb.folded hγ₁ (secondPrice B a L 8) hδ] with γ hγ he hs
  intro C' a' L' f hf hC hi
  have ht : Residual b γ γ₁ q T δ := fun t ht =>
    hs (q t) (slice_second (hq.slice t ht) 8)
  obtain ⟨u,d,K,s,M,hu₀,hu,hm⟩ := hr hγ he.le ht hf hC hi
  exact ⟨u,d,K,s,M,hu₀,hu,ClassicalUpgrade.Third.classical hu hγ hb hT,hu.all_rates hγ hb,hm⟩

end Stability
end Continuation
end FengWangKac.Boltzmann
