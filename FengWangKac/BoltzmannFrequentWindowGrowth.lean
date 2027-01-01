import FengWangKac.BoltzmannFrequentWindowOrder

/-! # Geometric height parameters and linear bounds on dyadic frequency indices -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace FrequentWindow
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
open Partial hiding frequency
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
open MixedWindow
variable {X₀ X₂ Y₂ M₁ M₂ D₃ N₂ N₃ a₄ b₂ : ℝ} {b₃ : ℕ} {F₂ : ℕ → ℝ}

theorem parameters (hγ : VerySoft γ) (hq : 3 < Q) (D : ℝ) :
    ∃ W > (1:ℝ), D*2^(BalanceTail.exponent γ Q) ≤ W^((Q-3)*index γ) := by
  have he := tendsto_rpow_atTop (mul_pos (sub_pos.mpr hq) (index_mem hγ).1)
  exact ((eventually_gt_atTop 1).and (he.eventually (eventually_ge_atTop _))).exists

theorem growth (hγ : VerySoft γ) (ha : 0 < BalanceTail.exponent γ Q)
    (hG : 1 ≤ G₀) (hW : 1 < W₀) (d : ℝ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : ℕ, 1 ≤ i → ∀ M > (0:ℝ), M < (W₀^i)^d →
      frequency γ Q (size G₀ W₀ Q i) M ≤ (2:ℝ)^(m*i) := by
  let Z := (G₀*W₀^(Q-3))^(index γ)*(W₀^d)^(BalanceTail.exponent γ Q)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max 1 Z) (by norm_num : (1:ℝ) < 2)
  obtain ⟨hm',hZ⟩ := max_lt_iff.mp hm
  have hW' := (one_pos.trans hW).le
  have hG' := zero_le_one.trans hG
  refine ⟨m,Nat.pos_of_ne_zero fun h => ?_,?_⟩
  · simp [h] at hm'
  intro i hi M hM h
  have hz : 0 ≤ Z := by unfold Z; positivity
  rw [pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ hz hZ.le i)
  unfold Z
  rw [mul_pow,Real.rpow_pow_comm (by positivity),Real.rpow_pow_comm (by positivity),
    mul_pow,Real.rpow_pow_comm hW',Real.rpow_pow_comm hW']
  have he := pow_le_pow_right₀ hG hi
  rw [pow_one] at he
  exact mul_le_mul (Real.rpow_le_rpow (by unfold size; positivity)
    (mul_le_mul_of_nonneg_right he (by positivity)) (index_mem hγ).1.le)
    (Real.rpow_le_rpow hM.le h.le ha.le) (by positivity) (by positivity)

theorem dyadic (h₁ : ∀ i, 1 ≤ F₂ i) (h₂ : ∀ i, 2*F₂ i ≤ F₂ (i+1)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ i, (2:ℝ)^(a i) ≤ F₂ i ∧ F₂ i < 2*(2:ℝ)^(a i) := by
  choose a ha hb using fun i => exists_nat_pow_near (h₁ i) (by norm_num : (1:ℝ) < 2)
  have he (i) : F₂ i < 2*(2:ℝ)^(a i) := by rw [mul_comm,← pow_succ]; exact hb i
  refine ⟨a,strictMono_nat_of_lt_succ fun i => ?_,fun i => ⟨ha i,he i⟩⟩
  have h := (mul_le_mul_of_nonneg_left (ha i) (by norm_num : (0:ℝ) ≤ 2)).trans
    (h₂ i) |>.trans_lt (he (i+1))
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (lt_of_mul_lt_mul_left h (by norm_num))

end FrequentWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
