import FengWangKac.BoltzmannCriticalTailVolume
import FengWangKac.BoltzmannUniformScoreLimit

/-! # Cutting a critical distribution estimate off at a finite density -/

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

theorem remote (hf : Density f) (hM : 0 < M) (hU : 1 ≤ U) (hn : 3*P ≤ (n:ℝ))
    (hc : Expected volume (fun v => bracket v^n*f v^3) B) :
    remainder M U f ≤ B*U^(-(3*P))*M^(-2:ℝ) := by
  have hu := one_pos.trans_le hU
  rw [Real.rpow_neg hu.le,Real.rpow_neg hM.le,Real.rpow_two,← div_eq_mul_inv,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),
    remainder,← integral_mul_const,← integral_mul_const]
  refine le_trans (integral_mono (((outer_int hf hM U).mul_const _).mul_const _)
    hc.integrable (fun v => ?_)) hc.le
  have h₀ := hf.nonneg v
  have hb := bracket_pos v
  by_cases hv : U ≤ bracket v
  · rw [outer,indicator_of_mem (show v ∈ {v | U ≤ bracket v} from hv),mul_comm _ (U^_)]
    have he : U^(3*P) ≤ bracket v^n := by
      apply (Real.rpow_le_rpow_of_exponent_le hU hn).trans
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ hu.le hv _
    refine mul_le_mul he ?_ (by unfold Superlevel.excess; positivity) (by positivity)
    by_cases h : M ≤ f v
    · rw [Superlevel.excess,max_eq_left (sub_nonneg.mpr h)]
      calc
        _ ≤ f v * f v ^ 2 := mul_le_mul (sub_le_self _ hM.le)
          (pow_le_pow_left₀ hM.le h _) (by positivity) h₀
        _ = _ := by ring
    rw [Superlevel.excess,max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),zero_mul]
    positivity
  rw [outer,indicator_of_notMem (show v ∉ {v | U ≤ bracket v} from hv),zero_mul,zero_mul]
  positivity

theorem layer_price (hM : 0 < M) (hP : 2 ≤ P) (hX : 0 ≤ X)
    (h : M^P * W₀ ≤ X) :
    M * W₀ + 2*X*(2*M)^(1-P) ≤ 2*X*M^(1-P) := by
  have he := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
    (show 1-P ≤ -1 by linarith)
  rw [Real.rpow_neg_one] at he
  have hh : M*W₀ ≤ X*M^(1-P) := by
    rw [Real.rpow_sub hM,Real.rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h hM.le)
  rw [Real.mul_rpow (by norm_num) hM.le]
  linarith only [hh,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ X*M^(1-P))]

theorem sum_layers (hf : Density f) (hM : 0 < M) (hP : 2 ≤ P)
    (hX : 0 ≤ X)
    (hh : ∀ L ∈ Ico M R, L^P*volume.real (region L U f) ≤ X)
    (hc : ∀ L ≥ R, remainder L U f ≤ Y)
    (i : ℕ) (hi : R ≤ M*2^i) :
    remainder M U f ≤ 2*X*M^(1-P)+Y := by
  induction i generalizing M with
  | zero =>
    rw [pow_zero,mul_one] at hi
    exact (hc M hi).trans (le_add_of_nonneg_left (by positivity))
  | succ i ih =>
    by_cases hm : M < R
    · have hl := layer_price hM hP hX (hh M ⟨le_rfl,hm⟩)
      have hz := ih (by positivity : 0 < 2*M)
        (fun L h => hh L ⟨(by linarith only [h.1,hM]),h.2⟩)
        (by rw [pow_succ] at hi; exact hi.trans_eq (by ring))
      linarith only [layer hf hM U,hl,hz]
    exact (hc M (le_of_not_gt hm)).trans (le_add_of_nonneg_left (by positivity))

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
