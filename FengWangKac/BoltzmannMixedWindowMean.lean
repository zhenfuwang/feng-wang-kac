import FengWangKac.BoltzmannMixedWindowExclusion

/-! # A lower bound on the time average at the selected velocity and density -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MixedWindow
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
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}

def span (b : Angular) (γ Q K : ℝ) :=
  lagFactor b γ Q K * 2^(BalanceTail.exponent γ Q)

theorem span_pos (b : Angular) (ha : 0 < BalanceTail.exponent γ Q) (hk : 0 < K) :
    0 < span b γ Q K :=
  mul_pos (lagFactor_pos b ha hk) (by positivity)

theorem elapsed (hK : 0 < K) (hM : 0 < M) (hX : 0 < X)
    (ha : 0 < BalanceTail.exponent γ Q) (hB : B = frequency γ Q X M)
    (ht : T-lagFactor b γ Q K/B ≤ t) :
    X*(M/2)^(1-Q) ≤ b.betaTwo*(K*B)*(X*M^(1-Q))*(t-(T-span b γ Q K/B)) := by
  have hb := b.second_pos
  have hp := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha)
  have h₀ : 0 < B := hB.symm ▸ frequency_pos hX hM _ _
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _)
    (show 0 ≤ b.betaTwo*(K*B)*(X*M^(1-Q)) by positivity))
  rw [previous hM,span]
  have hh : T-lagFactor b γ Q K/B - (T-lagFactor b γ Q K*2^(BalanceTail.exponent γ Q)/B) =
      2^Q/(b.betaTwo*K*B) := by
    unfold lagFactor
    field_simp
    ring
  rw [hh]
  exact (mul_le_mul_of_nonneg_right (half_le_self (by positivity : 0 ≤ (2:ℝ)^Q))
    (by positivity : 0 ≤ X*M^(1-Q))).trans_eq (by field_simp)

theorem integral_lower (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hr : ∀ y ≥ 0, Ready (u y) γ R)
    (ha : 0 < BalanceTail.exponent γ Q) (hk : Prices γ Q (Fisher.information f) K)
    (h : Choice b ν₀ l R (8*K) P Q L δ)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hX : 1 ≤ X) (hM : 1 ≤ M)
    (hz : z = X*M^(P-Q)) (hB : B = frequency γ Q X M)
    (hs : s = T-span b γ Q K/B) (hs₀ : 0 ≤ s)
    (hm : Miss u γ Q X K T (lagFactor b γ Q K/X^(index γ)) M) :
    X*M^(1-Q)/2 < CriticalWindow.price b (K*B) Q *
      (∫ y in s..T, CriticalWindow.exterior u M (CriticalWindow.speed δ z P) y) := by
  have hx := one_pos.trans_le hX
  have h₀ := one_pos.trans_le hM
  have h₁ := current_edge hx h₀ γ Q T (lagFactor b γ Q K)
  have h₂ := previous_edge hx h₀ γ Q T (lagFactor b γ Q K)
  rw [← hB] at h₁
  rw [← hB,← span,← hs] at h₂
  obtain ⟨h₀',t,ht,hτ,hh⟩ := hm
  have hg := (edge_gap h₀ (div_pos (lagFactor_pos b ha hk.positive)
    (by positivity)) ha T).trans_le hτ
  rw [h₂] at hg
  rw [h₁] at hτ
  have hB' : 0 < B := hB.symm ▸ frequency_pos hx h₀ _ _
  have hK := hk.positive
  have hu := b.second_pos
  have hi := (tail_mono (hl.density s hs₀) (half_pos h₀) (half_le_self h₀.le)).trans
    (h₀' s ⟨hs₀,hg.trans ht.2⟩ h₂.le).1
  have hy := elapsed hK h₀ hx ha hB hτ
  rw [← hs] at hy
  let V := CriticalWindow.speed δ z P
  have hv := CriticalWindow.continuous hl h₀ V
  have hp := CriticalWindow.price_pos b (mul_pos hK hB') Q
  have he' : (∫ y in s..t, CriticalWindow.exterior u M V y) ≤
      ∫ y in s..T, CriticalWindow.exterior u M V y := by
    have h₃ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hv.intervalIntegrable s t) (hv.intervalIntegrable t T)
    exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2.le
      (fun y _ => CriticalWindow.nonnegative _ _ _ _))).trans_eq h₃
  by_contra! hy'
  have hi' := (mul_le_mul_of_nonneg_left he' hp.le).trans hy'
  obtain ⟨y,hyt,hg',hd⟩ := descent_mean hl hs₀ hg.le h₀ (by positivity)
    (by positivity) (hi.trans hy) hp hv (CriticalWindow.nonnegative _ _ _) hi' hh
  have hy₀ : y ∈ Ico (0:ℝ) T := ⟨hs₀.trans hyt.1.le,hyt.2.trans_lt ht.2⟩
  have hy₁ := h₂.le.trans hyt.1.le
  have hy₂ : K*B = BalanceTail.rate γ Q K X M := by rw [hB,LossWindow.frequency,BalanceTail.rate,mul_assoc]
  apply no_contact hl hb hy₀.1 (hr _ hy₀.1) h hP he hK hM hx hz hy₂ _ (h₀' y hy₀ hy₁).1 hg' hd
  rw [hy₂]
  exact upgrade hl hk hX h₀ h₀' hy₀ hy₁

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
