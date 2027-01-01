import FengWangKac.BoltzmannLossWindowPersistence

/-! # A whole interval above the endpoint weak distribution threshold -/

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

/-- The exponent is fixed by p₀(3+γ)=3. -/
def threshold (p₀ : ℝ) := ((2:ℝ)^p₀*2)⁻¹

theorem threshold_pos (p₀ : ℝ) : 0 < threshold p₀ := by unfold threshold; positivity

theorem identity (he : p₀*(3+γ) = 3) (hX : 0 < X) (hM : 0 < M) (Q : ℝ) :
    (frequency γ Q X M)^p₀ * M^(1-p₀) = X*M^(1-Q) := by
  have hi : index γ*p₀ = 1 := by unfold index; linarith only [he]
  have ha : BalanceTail.exponent γ Q*p₀+(1-p₀) = 1-Q := by
    unfold BalanceTail.exponent
    linarith only [congrArg (Q*·) hi]
  rw [frequency,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hX.le,hi,Real.rpow_one,← Real.rpow_mul hM.le,mul_assoc,
    ← Real.rpow_add hM,ha]

theorem weak_fails (hf : Density f) (hp : 2 ≤ p₀) (he : p₀*(3+γ) = 3)
    (hX : 0 < X) (hM : 0 < M)
    (h : X*M^(1-Q)/2 < tail (M/2) f) :
    ¬ HighTail.Weak f p₀ (M/2) (threshold p₀*(frequency γ Q X M)^p₀) := by
  intro hh
  have h₀ := threshold_pos p₀
  have hr := frequency_pos hX hM γ Q
  have ha := integrate hf (half_pos hM) hp (by positivity) hh
  rw [previous hM,← mul_assoc 2 (threshold p₀),
    mul_assoc (2*threshold p₀) ((frequency γ Q X M)^p₀),identity he hX hM] at ha
  unfold threshold at ha
  apply h.not_ge
  apply ha.trans_eq
  field_simp

theorem Lasts.endpoint (hl : S.Limit φ u) (hp : 2 ≤ p₀) (he : p₀*(3+γ) = 3)
    (hX : 0 < X) (hM : 0 < M) (hR : R = frequency γ Q X M)
    (h : Lasts u T M (X*M^(1-Q)) R c D) :
    ∃ t ∈ Ico (T-D/R) T, 0 ≤ t-c/R ∧
      ∀ s ∈ Icc (t-c/R) t, ¬ HighTail.Weak (u s) p₀ (M/2) (threshold p₀*R^p₀) := by
  obtain ⟨t,ht,hn,hh⟩ := h
  refine ⟨t,ht,hn,fun s hs => ?_⟩
  rw [hR]
  exact weak_fails (hl.density _ (hn.trans hs.1)) hp he hX hM (hh _ hs)

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
