import FengWangKac.BoltzmannLossWindowEscape

/-! # Arbitrarily high frequencies carrying concentration far up the density tail -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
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
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)

theorem grow (hγ : VerySoft γ) (ha : 0 < BalanceTail.exponent γ Q) (B : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ X ≥ (1:ℝ), B ≤ frequency γ Q X M := by
  have h := tendsto_rpow_atTop ha
  filter_upwards [h.eventually (eventually_ge_atTop B),eventually_gt_atTop 0] with M hm hM
  intro X hX
  exact hm.trans (le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow hX (index_mem hγ).1.le))

theorem order (hγ : VerySoft γ) (hν : 0 < ν₀) (hc : γ+ν₀ < -2) :
    ∃ Q : ℝ, 3 ≤ Q ∧ 3 < Q*(3+γ+ν₀) ∧ 0 < BalanceTail.exponent γ Q := by
  have hp : 0 < 3+γ+ν₀ := by linarith only [hγ.1,hν]
  let P := 3/(3+γ+ν₀)
  have hP : 0 < P := by unfold P; positivity
  have he : P*(3+γ+ν₀) = 3 := div_mul_cancel₀ _ hp.ne'
  obtain ⟨Q,hq,hq',ha⟩ := CriticalTail.order hγ hc hP he
    (show 0 < P*ν₀/3 by positivity)
  exact ⟨Q,hq',he.symm.trans_lt (mul_lt_mul_of_pos_right hq hp),ha⟩

theorem detect (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hq : 3 ≤ Q) (hQ : 3 < Q*(3+γ+ν₀)) (ha : 0 < BalanceTail.exponent γ Q)
    (hk : Prices γ Q (Fisher.information f) K)
    (hH : 0 < H) (hC : 0 < C) :
    ∃ᶠ R : ℝ in atTop, ∃ M > (0:ℝ), ∃ X ≥ (1:ℝ), R = frequency γ Q X M ∧
      C*R^(1/(-γ-2)) < M/2 ∧
      Lasts u T M (X*M^(1-Q)) R (length b γ Q K H) H := by
  obtain ⟨P₂⟩ := RightPeak.powers S.soft hb.exponent.1 rfl (by linarith only [hc])
  obtain ⟨B,hB,hb'⟩ := CriticalWindow.cubic_start hl hq
  apply frequently_atTop.mpr
  intro N
  have he := (grow S.soft ha N).and ((grow S.soft ha (H*2^(BalanceTail.exponent γ Q)/T)).and
    (escape hl hb P₂ ht.le hH hC Q))
  obtain ⟨U,hU⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop 1))
  have hu := (hU U le_rfl).2
  let X := B*U^(Q-3)
  have hx : 1 ≤ X := (hb' U hu).1
  have hx' := one_pos.trans_le hx
  obtain ⟨M,hm,h⟩ := first hl hb hc ht hs hq hQ ha hk hu hx
    (by positivity : 0 < H/X^(index γ)) (hb' U hu).2
  obtain ⟨⟨h₁,h₂,h₃⟩,hm'⟩ := hU M hm
  have hM := one_pos.trans_le hm'
  let R := frequency γ Q X M
  have hr : 0 < R := frequency_pos hx' hM _ _
  have hp : H*2^(BalanceTail.exponent γ Q)/R ≤ T := by
    rw [div_le_iff₀ hr,mul_comm T]
    exact (div_le_iff₀ ht).mp (h₂ X hx)
  refine ⟨R,h₁ X hx,M,hM,X,hx,rfl,?_,h.lasts hl hk hx hM rfl rfl hp⟩
  obtain ⟨_,t,ht',hg,hf⟩ := h
  rw [current_edge hx' hM] at hg
  exact h₃ X hx' t ⟨ht'.1,ht'.2.le⟩ (by linarith only [hg]) hf

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
