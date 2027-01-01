import FengWangKac.BoltzmannMixedWindowFraction

/-! # Recovering a joint distribution witness from exterior excess -/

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

theorem integrate (hf : Density f) (hM : 0 < M) (hP : 2 ≤ P) (hX : 0 ≤ X)
    (h : ∀ L ≥ M, L^P * volume.real (region L V₀ f) ≤ X) : CriticalTail.remainder M V₀ f ≤ 2*X*M^(1-P) := by
  have he (n : ℕ) : CriticalTail.remainder M V₀ f + 2*X*(2^n*M)^(1-P) ≤
      2*X*M^(1-P) + CriticalTail.remainder (2^n*M) V₀ f := by
    induction n with
    | zero => simp only [pow_zero,one_mul,add_comm,le_refl]
    | succ n ih =>
      have hm : M ≤ 2^n*M := le_mul_of_one_le_left hM.le (one_le_pow₀ (by norm_num))
      have hn := hM.trans_le hm
      rw [pow_succ',mul_assoc (2:ℝ) (2^n) M]
      linarith only [ih,CriticalTail.layer hf hn V₀,layer_price hn hP hX (h _ hm)]
  have ht := (HighTail.tail_tendsto hf hM).const_add (2*X*M^(1-P))
  rw [add_zero] at ht
  refine ge_of_tendsto' ht fun n => ?_
  refine (le_add_of_nonneg_right (by positivity : 0 ≤ 2*X*(2^n*M)^(1-P))).trans ?_
  exact (he n).trans (add_le_add le_rfl (outer_le hf (by positivity) _))

theorem witness (hf : Density f) (hM : 0 < M) (hp : 2 ≤ p₁) (hV : 1 ≤ V₀)
    (hK : 0 < K) (w₀ : ℝ)
    (he : 2*K < M^(p₁-1)*CriticalTail.remainder M V₀ f * V₀^w₀) :
    ∃ L ≥ M, K < L^p₁*volume.real (region L V₀ f)*V₀^w₀ := by
  have hv := one_pos.trans_le hV
  by_contra! h
  have hh := integrate hf hM hp (by positivity : 0 ≤ K/V₀^w₀)
    (fun L hl => (le_div_iff₀ (by positivity)).mpr (h L hl))
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ M^(p₁-1)))
    (by positivity : 0 ≤ V₀^w₀)
  apply he.not_ge
  refine ht.trans_eq ?_
  rw [show 1-p₁ = -(p₁-1) by ring,Real.rpow_neg hM.le]
  field_simp

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
