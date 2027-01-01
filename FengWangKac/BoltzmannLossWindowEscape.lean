import FengWangKac.BoltzmannLossWindowBackward

/-! # The failing density is arbitrarily far above the natural density scale -/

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

theorem frequency_id (hX : 0 < X) (hM : 0 < M) (he : γ+2 = -A) (Q : ℝ) :
    frequency γ Q X M = ((X*M^(1-Q))*M^2)^(index γ)*M^A := by
  have hi : (1-Q+2)*index γ + A = BalanceTail.exponent γ Q := by
    unfold BalanceTail.exponent index
    linarith only [he]
  rw [mul_assoc X,← Real.rpow_two M,← Real.rpow_add hM,
    Real.mul_rpow hX.le (by positivity),← Real.rpow_mul hM.le,mul_assoc,
    ← Real.rpow_add hM,hi,frequency]

theorem escape (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (P₂ : Powers γ ν₀ A) (ht : 0 ≤ T) (hH : 0 < H) (hC : 0 < C) (Q : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ X > (0:ℝ), ∀ t ∈ Icc (0:ℝ) T,
      T-t ≤ H/frequency γ Q X M → X*M^(1-Q) < tail M (u t) →
      C*(frequency γ Q X M)^(1/A) < M/2 := by
  have hp := (index_mem S.soft).1
  have ha := P₂.pos
  let L := (2*C)^A
  have hL : 0 < L := by unfold L; positivity
  let ε := (L⁻¹)^((index γ)⁻¹)
  have hε : 0 < ε := by unfold ε; positivity
  have hv : ε^(index γ) = L⁻¹ := Real.rpow_inv_rpow (by positivity) hp.ne'
  filter_upwards [eventually_gt_atTop 0,backward hl hb P₂ ht (mul_pos hH hL) hε]
    with M hM hh
  intro X hX t ht' hτ hy
  have hr := frequency_pos hX hM γ Q
  have hm : L*frequency γ Q X M < M^A := by
    by_contra! he
    have h₁ : H/frequency γ Q X M ≤ H*L/M^A := by
      rw [div_le_div_iff₀ hr (by positivity)]
      exact (mul_le_mul_of_nonneg_left he hH.le).trans_eq (by ring)
    have h₂ := (lt_div_iff₀ (by positivity : 0 < M^2)).mp
      (hy.trans_le (hh t ht' (hτ.trans h₁)))
    have h₃ := (Real.rpow_lt_rpow (by positivity) h₂ hp).trans_eq hv
    rw [frequency_id hX hM P₂.kinetic] at he
    exact he.not_gt ((mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right h₃ (by positivity : 0 < M^A)) hL).trans_eq
        (by field_simp))
  have h₀ := Real.rpow_lt_rpow (by positivity) hm (by positivity : 0 < 1/A)
  unfold L at h₀
  rw [one_div,Real.mul_rpow (by positivity) hr.le,Real.rpow_rpow_inv
    (by positivity) ha.ne',Real.rpow_rpow_inv hM.le ha.ne'] at h₀
  rw [one_div]
  linarith only [h₀]

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
