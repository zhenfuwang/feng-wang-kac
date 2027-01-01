import FengWangKac.BoltzmannHighTailGlobal

/-! # A weak distribution estimate bounds the integrated excess -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}

theorem one_step (hM : 0 < M) (hP : 2 ≤ P) (hX : 0 ≤ X)
    (h : M^P * Superlevel.size M f ≤ X) :
    M * Superlevel.size M f + 2*X*(2*M)^(1-P) ≤ 2*X*M^(1-P) := by
  have he := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
    (show 1-P ≤ -1 by linarith)
  rw [Real.rpow_neg_one] at he
  have hh : M*Superlevel.size M f ≤ X*M^(1-P) := by
    rw [Real.rpow_sub hM,Real.rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h hM.le)
  rw [Real.mul_rpow (by norm_num) hM.le]
  linarith only [hh,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ X*M^(1-P))]

theorem integrate (hf : Density f) (hM : 0 < M) (hP : 2 ≤ P) (hX : 0 ≤ X)
    (h : HighTail.Weak f P M X) : tail M f ≤ 2*X*M^(1-P) := by
  have he (n : ℕ) : tail M f + 2*X*(2^n*M)^(1-P) ≤
      2*X*M^(1-P) + tail (2^n*M) f := by
    induction n with
    | zero => simp only [pow_zero,one_mul,add_comm,le_refl]
    | succ n ih =>
      have hm : M ≤ 2^n*M := le_mul_of_one_le_left hM.le (one_le_pow₀ (by norm_num))
      have hn := hM.trans_le hm
      rw [pow_succ',mul_assoc (2:ℝ) (2^n) M]
      linarith only [ih,HighTail.layer hf hn,one_step hn hP hX (h _ hm)]
  have ht := (HighTail.tail_tendsto hf hM).const_add (2*X*M^(1-P))
  rw [add_zero] at ht
  exact ge_of_tendsto' ht fun n =>
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*X*(2^n*M)^(1-P))).trans (he n)

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
