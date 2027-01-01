import FengWangKac.BoltzmannCriticalTailSettings

/-! # Iterating critical smallness without assuming bounded intermediate slices -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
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

namespace Settings
variable (h : Settings b u γ ν₀ l T R K P Q L δ H U X (Fisher.information f))
include h

theorem drop (hM : U ≤ M) (ht : t ∈ Ioo (edge T γ Q H (M/2)) T)
    (he : X*M^(1-Q) ≤ tail M (u t)) :
    Drop (u t) b ν₀ l R (4*BalanceTail.rate γ Q K X M) Q X M := by
  have hw := h.thin M hM t ht
  have hm := h.base.trans hM
  have hp := one_pos.trans_le hm
  have hx := one_pos.trans_le h.level
  rw [show 4*BalanceTail.rate γ Q K X M = BalanceTail.rate γ Q (4*K) X M by
    unfold BalanceTail.rate
    ring]
  refine h.angles.drop h.pos h.critical hm hx ?_ hw
  apply le_of_mul_le_mul_right _ (show 0 < M^(1-P) by positivity)
  rw [rescale hp (show X*M^(P-Q) = X*M^(P-Q) from rfl)]
  exact he.trans (hw.total.trans (half_le_self (mul_nonneg h.angles.positive.le (by positivity))))

theorem step (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hM : 0 < M) (h₀ : Stage u γ Q X K T H (M/2)) :
    Stage u γ Q X K T H M := by
  have hx := one_pos.trans_le h.level
  have hk := h.prices.positive
  have hc (y) (hy : y ∈ Ico (0:ℝ) T) (he : edge T γ Q H (M/2) ≤ y) :
      CappedLoss.Bound (u y) γ M (BalanceTail.rate γ Q K X M) := by
    have hz := h.prices.double S.soft (hl.density y hy.1) hx (half_pos hM)
      (h₀ y hy he).2 (h₀ y hy he).1
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hz
  intro t ht hτ
  have hg := (edge_gap hM h.delay h.increasing T).trans_le hτ
  refine ⟨?_,hc t ht hg.le⟩
  rcases le_total M U with hm|hm
  · exact h.initial hl ht.1 hM hm
  let s := edge T γ Q H (M/2)
  have hs : 0 ≤ s := h.start _ hm
  have hs' : s ∈ Ico (0:ℝ) T := ⟨hs,hg.trans ht.2⟩
  have hi := (tail_mono (hl.density s hs) (half_pos hM) (half_le_self hM.le)).trans
    ((h₀ s hs' le_rfl).1.trans (CriticalTail.lag h.increasing hk hM h.level S.soft h.lag hτ))
  have hp := b.second_pos
  have ha := BalanceTail.rate_pos γ Q hk hx hM
  by_contra! he
  obtain ⟨y,hy,he',hd⟩ := descent hl hs hg.le hM (by positivity) (by positivity) hi he
  have hy' : y ∈ Ico (0:ℝ) T := ⟨hs.trans hy.1.le,hy.2.trans_lt ht.2⟩
  exact (prevents (h.drop hm ⟨hy.1,hy'.2⟩ he') hl hb hy'.1 hM hx ha
    (h.reserve _ hy'.1) (hc _ hy' hy.1.le) (h₀ y hy' hy.1.le).1 he').not_ge hd

end Settings

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
