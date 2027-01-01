import FengWangKac.BoltzmannLossWindowInterval

/-! # A full interval of superlevel concentration before any first failing stage -/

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

def Lasts (u : ℝ → Velocity → ℝ) (T M Y R c D : ℝ) : Prop :=
  ∃ t ∈ Ico (T-D/R) T, 0 ≤ t-c/R ∧
    ∀ s ∈ Icc (t-c/R) t, Y/2 < tail (M/2) (u s)

theorem Miss.lasts (hl : S.Limit φ u) (hk : Prices γ Q (Fisher.information f) K)
    (hX : 1 ≤ X) (hM : 0 < M) (hR : R = frequency γ Q X M)
    (hc : c = length b γ Q K D) (hp : D*2^(BalanceTail.exponent γ Q)/R ≤ T)
    (h : Miss u γ Q X K T (D/X^(index γ)) M) :
    Lasts u T M (X*M^(1-Q)) R c D := by
  have hx := one_pos.trans_le hX
  have hr : 0 < R := hR.symm ▸ frequency_pos hx hM _ _
  have h₁ := current_edge hx hM γ Q T D
  have h₂ := previous_edge hx hM γ Q T D
  rw [← hR] at h₁ h₂
  obtain ⟨h₀,t,ht,he,hx'⟩ := h
  rw [h₁] at he
  have hw := within hr hc he
  have hs := (sub_nonneg.mpr hp).trans hw
  refine ⟨t,⟨he,ht.2⟩,hs,fun s hst => ?_⟩
  have hz := hs.trans hst.1
  have hh : CappedLoss.Majorant u γ (2*(M/2)) s t (fun _ => K*R) := by
    refine ⟨integrable_const _,Eventually.of_forall (fun _ => (mul_pos hk.positive hr).le),?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy' : y ∈ Ico (0:ℝ) T := ⟨hz.trans hy.1.le,hy.2.trans_lt ht.2⟩
    have hg := upgrade hl hk hX hM h₀ hy' (h₂.le.trans ((hw.trans hst.1).trans hy.1.le))
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),hR,frequency,← mul_assoc]
    exact hg
  have hf := HighTail.double hl hz (right_mem_Icc.mpr hst.2) (half_pos hM) hh
    (short hr hk.positive hc hst)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hf
  linarith only [hx',hf]

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
