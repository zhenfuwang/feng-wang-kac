import FengWangKac.BoltzmannCriticalTailEndpoint

/-! # Choosing the density exponent and fitting the backward time windows -/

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

open HighTail (index index_mem)

theorem order (hγ : VerySoft γ) (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hu : a < P*ν₀/3) :
    ∃ Q > P, 3 ≤ Q ∧ a < BalanceTail.exponent γ Q := by
  have h₁ : 3 < P := by
    linarith only [he,mul_lt_mul_of_pos_left hc hP]
  have ht : BalanceTail.exponent γ P = P*ν₀/3 := by
    unfold BalanceTail.exponent index
    linarith only [he]
  have hh : a < 1-P*index γ := hu.trans_eq ht.symm
  let Q := (P+(1-a)/index γ)/2
  have hθ := (index_mem hγ).1
  have hb : P < (1-a)/index γ := (lt_div_iff₀ hθ).mpr (by linarith)
  have hp : P < Q := by unfold Q; linarith only [hb]
  have hq : Q*index γ < 1-a :=
    (lt_div_iff₀ hθ).mp (by unfold Q; linarith only [hb])
  exact ⟨Q,hp,(h₁.trans hp).le,by unfold BalanceTail.exponent; linarith only [hq]⟩

/-- The condition only concerns large levels and times strictly before the tested time. -/
def Small (u : ℝ → Velocity → ℝ) (T P a δ : ℝ) : Prop :=
  ∀ᶠ M : ℝ in atTop, ∀ t ∈ Ioo (T-M^(-a)) T, Thin (u t) P δ M

theorem Small.windows (h : Small u T P a δ) (ht : 0 < T) (ha : 0 < a)
    (he : a < BalanceTail.exponent γ Q) (H : ℝ) :
    ∃ U ≥ (1:ℝ), (∀ M ≥ U, 0 ≤ edge T γ Q H (M/2)) ∧
      ∀ M ≥ U, ∀ t ∈ Ioo (edge T γ Q H (M/2)) T, Thin (u t) P δ M := by
  let e := BalanceTail.exponent γ Q
  have hu := BalanceTail.powers (neg_lt_neg he) one_pos (H*2^e)
  have hw := (tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds ht)
  have hf : ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧ 0 ≤ edge T γ Q H (M/2) ∧
      ∀ t ∈ Ioo (edge T γ Q H (M/2)) T, Thin (u t) P δ M := by
    filter_upwards [h,hu,hw,eventually_ge_atTop 1] with M hh h₁ h₂ hM
    have hp := one_pos.trans_le hM
    have hv : T-M^(-a) ≤ edge T γ Q H (M/2) := by
      apply sub_le_sub_left
      rw [Real.rpow_neg hp.le,one_mul] at h₁
      rw [Real.div_rpow hp.le (by norm_num),div_div_eq_mul_div,div_eq_mul_inv]
      exact h₁.le
    exact ⟨hM,(sub_nonneg.mpr h₂.le).trans hv,fun t hy => hh t ⟨hv.trans_lt hy.1,hy.2⟩⟩
  obtain ⟨U,hU⟩ := eventually_atTop.1 hf
  exact ⟨U,(hU U le_rfl).1,fun M hm => (hU M hm).2.1,fun M hm => (hU M hm).2.2⟩

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
