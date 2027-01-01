import FengWangKac.BoltzmannCriticalMissGrid

/-! # Wide lag intervals at every large excess height -/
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
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

theorem all_heights (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : 0 < T) (hs : ¬ BoundedMean u (-γ-ν₀) ν₀ T)
    (hq : 3 ≤ Q) (hQ : Q*(3+γ+ν₀) = 3) (ha : 0 < BalanceTail.exponent γ Q)
    (hk : Prices γ Q (Fisher.information f) K)
    (hH : 0 < H) (hd : 2 ≤ d) (hc' : c ≤ log 2/(4*b.betaTwo*(d*K)))
    (hD : H+c ≤ H*d^(BalanceTail.exponent γ Q))
    (N : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∃ M ≥ N, 0 < M ∧
      Lasts u T M (X*M^(1-Q)) (frequency γ Q X M) c H := by
  obtain ⟨B,hB,hb'⟩ := CriticalWindow.cubic_start hl hq
  have he := (grow S.soft ha (H*d^(BalanceTail.exponent γ Q)/T)).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop N))
  obtain ⟨U,hU⟩ := eventually_atTop.mp he
  have hu := (hU U le_rfl).2.1
  filter_upwards [eventually_ge_atTop (B*U^(Q-3))] with X hX
  have hx : 1 ≤ X := (hb' U hu).1.trans hX
  have hx' := one_pos.trans_le hx
  obtain ⟨M,hm,h⟩ := wide_first hd hl ht hb.exponent.1 hs hq hQ ha hk hu hx
    (by positivity : 0 < H/X^(index γ)) (fun t ht' M hm =>
      ((hb' U hu).2 t ht' M hm).trans (mul_le_mul_of_nonneg_right hX
        (Real.rpow_nonneg hm.1.le _)))
  obtain ⟨h₂,hm',hm''⟩ := hU M hm
  have hM := one_pos.trans_le hm'
  let R := frequency γ Q X M
  have hr : 0 < R := frequency_pos hx' hM _ _
  have hp : H*d^(BalanceTail.exponent γ Q)/R ≤ T := by
    rw [div_le_iff₀ hr,mul_comm T]
    exact (div_le_iff₀ ht).mp (h₂ X hx)
  exact ⟨M,hm'',hM,h.lasts hl hk hx hM rfl hd ha hc' hD hp⟩

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
