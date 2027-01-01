import FengWangKac.BoltzmannCriticalWindowIntegral

/-! # Initialization at low density and a single exterior observation per high level -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}

structure Setup (b : Angular) (u : ℝ → Velocity → ℝ)
    (γ ν₀ l T R K P Q L δ H U X W₀ I : ℝ) : Prop where
  pos : 0 < P
  critical : P*(3+γ+ν₀) = 3
  power : 3 ≤ Q
  increase : 0 < BalanceTail.exponent γ P
  index_pos : 0 < W₀
  index_eq : 1/W₀ = ν₀/3
  prices : Prices γ Q I K
  angles : Choice b ν₀ l R (8*K) W₀ Q L δ
  delay : 0 < H
  lag : 2^Q ≤ b.betaTwo*K*H*(2^(P*ν₀/3)-1)
  base : 1 ≤ U
  starting : U^(Q-1) ≤ X
  reserve : ∀ t ≥ 0, Ready (u t) γ R
  start : ∀ M ≥ U, 0 ≤ edge T γ P H (M/2)
  bound : ∀ M ≥ U, test u (edge T γ P H (M/2)) T P (P*ν₀/3) W₀ (limit b K Q δ) M
    (speed δ (X*M^(P-Q)) W₀)

def Layer (u : ℝ → Velocity → ℝ) (γ P Q X K T H M : ℝ) : Prop :=
  ∀ t ∈ Ico (0:ℝ) T, edge T γ P H M ≤ t →
    tail M (u t) ≤ X*M^(1-Q) ∧ CappedLoss.Bound (u t) γ M (BalanceTail.rate γ Q K X M)

namespace Setup
variable (h : Setup b u γ ν₀ l T R K P Q L δ H U X W₀ (Fisher.information f))
include h

theorem level : 1 ≤ X :=
  (Real.one_le_rpow h.base (by linarith only [h.power] : 0 ≤ Q-1)).trans h.starting

theorem initial (hl : S.Limit φ u) (ht : 0 ≤ t) (hM : 0 < M) (hm : M ≤ U) :
    tail M (u t) ≤ X*M^(1-Q) := by
  have he := (Real.rpow_le_rpow hM.le hm (by linarith only [h.power] : 0 ≤ Q-1)).trans h.starting
  refine (tail_le_one (hl.density _ ht) hM).trans ?_
  rw [show 1-Q = -(Q-1) by ring,Real.rpow_neg hM.le,← div_eq_mul_inv,
    one_le_div (by positivity)]
  exact he

theorem small (hl : S.Limit φ u) (hM : 0 < M) (hm : M ≤ 1) :
    Layer u γ P Q X K T H M := by
  intro t ht _
  exact ⟨h.initial hl ht.1 hM (hm.trans h.base),h.prices.small S.soft h.power
    (hl.density t ht.1) (inverse_of_limit hl ht.1) h.level hM hm⟩

end Setup

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
