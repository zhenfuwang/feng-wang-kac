import FengWangKac.BoltzmannCriticalWindowSetup

/-! # Propagation through a doubled level under one time integral bound -/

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

namespace Setup
variable (h : Setup b u γ ν₀ l T R K P Q L δ H U X W₀ (Fisher.information f))
include h

theorem dominates (hX : 0 < X) (hM : 0 < M)
    (B : ℝ) (hB : B = budget K γ (X*M^(P-Q)) (P*ν₀/3) M) :
    BalanceTail.rate γ Q K X M ≤ B := by
  rw [scaled h.pos h.critical hX hM rfl,hB,budget]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h.prices.positive.le) (by positivity)

theorem step (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hM : 0 < M) (h₀ : Layer u γ P Q X K T H (M/2)) :
    Layer u γ P Q X K T H M := by
  have hx := one_pos.trans_le h.level
  have hk := h.prices.positive
  have hc (y) (hy : y ∈ Ico (0:ℝ) T) (he : edge T γ P H (M/2) ≤ y) :
      CappedLoss.Bound (u y) γ M (BalanceTail.rate γ Q K X M) := by
    have hz := h.prices.double S.soft (hl.density y hy.1) hx (half_pos hM)
      (h₀ y hy he).2 (h₀ y hy he).1
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hz
  intro t ht hτ
  have hg := (edge_gap hM h.delay h.increase T).trans_le hτ
  refine ⟨?_,hc t ht hg.le⟩
  rcases le_total M U with hm|hm
  · exact h.initial t ht.1 M ⟨hM,hm⟩
  let s := edge T γ P H (M/2)
  have hs : 0 ≤ s := h.start _ hm
  have hs' : s ∈ Ico (0:ℝ) T := ⟨hs,hg.trans ht.2⟩
  let z := X*M^(P-Q)
  let B := budget K γ z (P*ν₀/3) M
  have hp := b.second_pos
  have hf := budget_pos hk hM γ z (P*ν₀/3)
  have hB : 0 < B := hf
  have hi := (tail_mono (hl.density s hs) (half_pos hM) (half_le_self hM.le)).trans
    ((h₀ s hs' le_rfl).1.trans
      (lag_bound hk hM hx (exponent_eq h.critical).symm h.lag hτ (show B = _ from rfl)))
  have hδ := h.angles.positive
  have hh := charge S.soft hδ (unit h.angles) h.index_pos hM hx hk rfl (show B = _ from rfl)
    (shorten hl hM ht.2.le (h.bound M hm))
  by_contra! he
  obtain ⟨y,hy,he',hd⟩ := descent_mean hl hs hg.le hM (by positivity)
    (by positivity) hi (price_pos b hB Q) (continuous hl hM _) (nonnegative _ _ _) hh he
  have hy' : y ∈ Ico (0:ℝ) T := ⟨hs.trans hy.1.le,hy.2.trans_lt ht.2⟩
  have hb' : CappedLoss.Bound (u y) γ M B := fun x =>
    (hc _ hy' hy.1.le x).trans (h.dominates hx hM B rfl)
  exact no_contact hl hb hy'.1 (h.reserve _ hy'.1) h.angles h.index_pos h.index_eq
    h.pos hk (h.base.trans hm) hx rfl rfl hb' (h₀ y hy' hy.1.le).1 he' hd

end Setup

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
