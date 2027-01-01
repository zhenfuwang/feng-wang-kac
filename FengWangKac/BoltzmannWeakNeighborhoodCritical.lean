import FengWangKac.BoltzmannWeakNeighborhoodChaos
import FengWangKac.BoltzmannCriticalCorollary

/-! # A strict supercritical strip around arbitrary critical data -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Neighborhood
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
variable {γ₁ γ₂ γ₃ C₄ a₅ B₄ L₄ A₄ H₃ H₄ e₃ D₂ d₃ τ₃ K₃ : ℝ}
variable {q₀ q₁ q₂ : ℝ → Velocity → ℝ}
open LongTime

/-- No reference trajectory is assumed. The perturbations are controlled only in
total variation, weak Lᵖ above level one, and one velocity moment. -/
theorem _root_.FengWangKac.Boltzmann.ISV.weak_crossing
    (hf : Datum g C a L) (hb : PowerAngles b β ν₀ (π/2) l D) (h₁ : VerySoft γ₁)
    (hg : Fisher.SphereGap (unfolded b) Λ₀) (hd : γ₁^2 ≤ 4*Λ₀)
    (hc : γ₁+ν₀ = -2) (hp : 3 < P) (hq' : P*(3+γ₁) < 3) :
    ∃ q₀, GlobalClassical b γ₁ q₀ ∧ q₀ 0 = g ∧
    ∃ n : ℕ, ∀ W₀ N₀ : ℝ, ∃ X > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ d > (0:ℝ),
      ∀ ⦃γ Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄
        (hf : Datum f C a L) (hγ : VerySoft γ), |γ-γ₁| < d → γ+ν₀ < -2 →
        ISV.Criterion (unfolded b) γ ν₀ Λ →
        (∀ M ≥ (1:ℝ), M^P*volume.real {v | M < f v} ≤ W₀) →
        moment (2*(n+6)) f ≤ N₀ → velocityL1 f g ≤ δ →
        let Z := particles hf.slice hb.folded hγ
        ∃ q, ISV.Conclusions b γ f C a q Z ∧ Relaxes q (equilibriumDensity f) ∧
          UniformFloor q ∧ UniformChaos Z q ∧
          ∀ t ≥ (0:ℝ), velocityL1 (q t) (q₀ t) ≤ ε ∧
            ∀ M > (0:ℝ), M^P*volume.real {v | M < q t v} ≤ X := by
  obtain ⟨q₀,hr,hu⟩ := classical_through_critical hf hb h₁ hg hd hc.ge
  have h₀ : Datum (q₀ 0) C a L := hu.initial.symm ▸ hf
  have hp' : 3 < P*(3+γ₁+ν₀) := by rwa [add_assoc,hc,show (3:ℝ)+ -2 = 1 by norm_num,mul_one]
  refine ⟨q₀,hr,hu.initial,?_⟩
  simpa only [hu.initial] using ISV.weak_neighborhood h₀ hr hb h₁ hg hd hc.le hp' hq'

end BalanceTail.Neighborhood
end FengWangKac.Boltzmann.Continuation.Viscosity
