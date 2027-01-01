import FengWangKac.BoltzmannLossWindowSelection

/-! # Propagation backwards on a fixed fraction of the natural loss time -/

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

def frequency (γ Q X M : ℝ) := X^(index γ)*M^(BalanceTail.exponent γ Q)
def length (b : Angular) (γ Q K D : ℝ) :=
  min (D*(2^(BalanceTail.exponent γ Q)-1)) (log 2/(4*b.betaTwo*K))

theorem frequency_pos (hX : 0 < X) (hM : 0 < M) (γ Q : ℝ) : 0 < frequency γ Q X M := by
  unfold frequency
  positivity

theorem length_pos (b : Angular) (ha : 0 < BalanceTail.exponent γ Q)
    (hK : 0 < K) (hD : 0 < D) : 0 < length b γ Q K D := by
  have h₂ := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha)
  have hp := b.second_pos
  have he := log_pos (by norm_num : (1:ℝ) < 2)
  exact lt_min (by positivity) (by positivity)

theorem previous_edge (hX : 0 < X) (hM : 0 < M) (γ Q T D : ℝ) :
    edge T γ Q (D/X^(index γ)) (M/2) = T-D*2^(BalanceTail.exponent γ Q)/frequency γ Q X M := by
  rw [edge,frequency,Real.div_rpow hM.le (by norm_num)]
  field_simp

theorem current_edge (hX : 0 < X) (hM : 0 < M) (γ Q T D : ℝ) :
    edge T γ Q (D/X^(index γ)) M = T-D/frequency γ Q X M := by
  rw [edge,frequency]
  field_simp

theorem within (hR : 0 < R) (hc : c = length b γ Q K D) (ht : T-D/R ≤ t) :
    T-D*2^(BalanceTail.exponent γ Q)/R ≤ t-c/R := by
  have h₁ : c ≤ D*(2^(BalanceTail.exponent γ Q)-1) := hc.le.trans (min_le_left _ _)
  have h₂ := div_le_div_of_nonneg_right h₁ hR.le
  rw [mul_sub,mul_one,sub_div] at h₂
  linarith only [ht,h₂]

theorem short (hR : 0 < R) (hK : 0 < K) (hc : c = length b γ Q K D)
    (hs : s ∈ Icc (t-c/R) t) :
    2*b.betaTwo*(∫ _y in Ioc s t, K*R) < log 2 := by
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hs.2,smul_eq_mul]
  have hp := b.second_pos
  have h₁ : c ≤ log 2/(4*b.betaTwo*K) := hc.le.trans (min_le_right _ _)
  have h₂ := (le_div_iff₀ (by positivity : 0 < 4*b.betaTwo*K)).mp h₁
  have h₃ := (le_div_iff₀ hR).mp (show t-s ≤ c/R by linarith only [hs.1])
  linarith only [log_pos (by norm_num : (1:ℝ) < 2),h₂,
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ b.betaTwo*K)]

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
