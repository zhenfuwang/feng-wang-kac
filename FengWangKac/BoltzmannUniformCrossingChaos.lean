import FengWangKac.BoltzmannUniformCrossingGlobal

/-! # Time-uniform chaos in a strip common to normalized data with integral controls -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace UniformCrossing
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}

open Fisher.PowerWeight

theorem _root_.FengWangKac.Boltzmann.ISV.weighted_crossing (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hτ : 0 < τ) (w : Velocity) (hI : 0 < I) :
    ∃ j : ℕ, ∀ N U : ℝ, 0 < U → ∃ d > (0:ℝ), ∃ M > (0:ℝ),
    ∀ ⦃γ Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a L) (hγ : VerySoft γ),
      γ+ν₀ < -2 → -2-d ≤ γ+ν₀ → ISV.Criterion (unfolded b) γ ν₀ Λ →
      info j f ≤ I → moment 2 f ≤ I → moment (2*(j+6)) f ≤ N →
      SameMoments f (thermal τ w) → (∀ v, f v ≤ U) →
      let Z := particles hf.slice hb.folded hγ
      ∃ q, ISV.Conclusions b γ f C a q Z ∧ Relaxes q (equilibriumDensity f) ∧
        UniformFloor q ∧ UniformChaos Z q ∧
        ∀ t ≥ 0, ∀ v, q t v ≤ M := by
  obtain ⟨j,hj⟩ := global hb hν hτ w hI
  refine ⟨j,fun N U hU => ?_⟩
  obtain ⟨d,hd,M,hM,h⟩ := hj N U hU
  refine ⟨d,hd,M,hM,?_⟩
  intro γ Λ C a L f hf hγ hc hδ hg hJ h₂ hm hw hu Z
  obtain ⟨q,hs,hr,hq⟩ := h hf hγ hc hδ hg.gap hg.square hJ h₂ hm hw hu
  exact ⟨q,⟨hr.initial,hs,hr.unique,hr.estimates,hr.fisher,hr.short⟩,
    hr.entropy,hr.lower,hr.chaos,hq⟩

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
