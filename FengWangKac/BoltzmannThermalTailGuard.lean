import FengWangKac.BoltzmannThermalTailSupply

/-! # Feeding the cubic estimate back into the velocity moments -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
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

structure Guard (b : Angular) (γ ν₀ l R B K P X V₀ N₀ : ℝ) (n : ℕ) : Prop
    extends Setup b γ ν₀ l R B K P X V₀ n where
  order : 0 < n
  radius : 0 < R
  large : 4*(B+(cube P X+1)) ≤ R^2
  bounds : ∀ ⦃T c C a A L : ℝ⦄ ⦃q : ℝ → Velocity → ℝ⦄, LogSolution b γ q T c C a A L →
    moment (2*(n+6)) (q 0) ≤ N₀ → (∀ t ∈ Icc 0 T, Expected volume (fun v => q t v^3) (cube P X+1)) →
    ∀ t ∈ Icc 0 T, moment (2*(n+6)) (q t) ≤ B

theorem Guard.seed (h : Guard b γ ν₀ l R B K P X V₀ N₀ n)
    (hl : S.Limit φ u)
    (hu : LogSolution b γ u₀ T c C a A L) (he : u₀ 0 = f)
    (hi : Decay f P (X/2^P)) (hN : moment (2*(n+6)) f ≤ N₀)
    (hz : Low u b γ T K P X V₀)
    (hc : ∀ t ∈ Icc 0 T, (∫ v, u₀ t v^3) ≤ cube P X+1) :
    ControlOn b u γ ν₀ l T R B K P X V₀ n := by
  have hj (t) (ht : t ∈ Icc 0 T) : Integrable (fun v => u₀ t v^3) := by
    apply (hl.cubic ht.1).integrable.congr
    filter_upwards [hl.agreement hu he ht] with v hv
    rw [hv]
  have hm := h.bounds hu (by rwa [he]) (fun t ht => ⟨hj t ht,hc t ht⟩)
  refine ⟨h.toSetup,hz,by rw [hl.initial]; exact hi,?_,?_⟩
  · intro t ht
    exact control hl hu he ht h.radius
      ((Uniform.moment_le (hu.slice _ ht) (by omega : 0 < 2*(n+6))
        (by omega : 2 ≤ 2*(n+6))).trans (hm t ht))
      (hc t ht) h.large
  intro t ht
  exact weighted (hu.slice _ ht) (hl.agreement hu he ht)
    ((Uniform.moment_le (hu.slice _ ht) (by omega : 0 < 2*(n+6))
      (by omega : n ≤ 2*(n+6))).trans (hm t ht)) h.order

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
