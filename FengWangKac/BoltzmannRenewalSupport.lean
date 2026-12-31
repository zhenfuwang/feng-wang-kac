import FengWangKac.BoltzmannRenewalLoss

/-! # The entropy at a chaotic time controls each later directing density -/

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

theorem one_threshold (hu : Marginal.Limit Z φ U) (hz : Chain b γ g I Z)
    (ht : 0 ≤ t) (Λ₁ : DeFinetti (fun k => U k t) J) (p : Observable)
    (he : ∀ δ > 0, ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ n, 2 ≤ n → (∫ V in high f p δ n, Z n t V) ≤ E n) :
    ∀ᵐ ω ∂Λ₁.μ, scalar p.ψ (Λ₁.f ω) ≤ threshold f p := by
  refine scalar_support (scalar_measurable Λ₁ p.regular.meas)
    (fun ω => (p.regular.scalar_range (Λ₁.density ω)).1)
    (fun n => p.regular.average_int Λ₁ (continuous_id.pow n)) ?_
  intro k
  have hh : expect (U (k+1) t) (tensorDensity p.ψ) ≤
      threshold f p * expect (U k t) (tensorDensity p.ψ) := by
    have hl := (tendsto_const_nhds (x := threshold f p)).add (fraction_limit.const_mul 2)
    rw [mul_zero,add_zero] at hl
    refine ge_of_tendsto' (hl.mul_const _) (fun n => ?_)
    obtain ⟨E,hE,h⟩ := he _ (fraction_range n).1
    exact product_step_at hu hz ht p k hE h
  rw [← p.regular.average_monomial Λ₁ (k+1) (hu.integrable _ _ ht),
    ← p.regular.average_monomial Λ₁ k (hu.integrable _ _ ht)] at hh
  exact hh

theorem later_support (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : Marginal.Limit (particles hf.slice hb.folded hγ) φ U)
    (hs : 0 ≤ s) (ht : s ≤ t) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (Λ₁ : DeFinetti (fun k => U k t) J) :
    ∀ᵐ ω ∂Λ₁.μ, Gibbs (version S σ s) (Λ₁.f ω) := by
  let P := ensemble (energyTest 0 0)
  have hz := chain hf.slice hb hν hγ hg hd
  have h (i : ℕ) := one_threshold hu hz (hs.trans ht) Λ₁ (P i)
    (fun _ hδ => empirical_tail hl hf hb.folded hγ hs ht hp _ hδ)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact gibbs_of_list (ensemble_complete _) (Λ₁.density ω) hω

theorem later_entropy (hl : S.Limit σ u₀) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : Marginal.Limit (particles hf.slice hb.folded hγ) φ U)
    (hs : 0 ≤ s) (ht : s ≤ t) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u₀ s)
    (Λ₁ : DeFinetti (fun k => U k t) J) :
    ∀ᵐ ω ∂Λ₁.μ,
      Integrable (fun v => Λ₁.f ω v*log (Λ₁.f ω v/thermal 1 0 v)) ∧
      velocityEntropy (Λ₁.f ω) (thermal 1 0) ≤ velocityEntropy (version S σ s) (thermal 1 0) := by
  filter_upwards [later_support hl hf hb hν hγ hg hd hu hs ht hp Λ₁] with ω hω
  have he := hω.entropy (Λ₁.density ω)
  exact ⟨he.integrable,he.le⟩

end Renewal
end FengWangKac.Boltzmann
