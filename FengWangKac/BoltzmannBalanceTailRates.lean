import FengWangKac.BoltzmannBalanceTailGrowth

/-! # Dyadic prices below the full loss exponent -/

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

open HighTail (index index_mem)

def exponent (γ P : ℝ) := 1-P*index γ

def rate (γ P K X M : ℝ) := K * X^(index γ) * M^(exponent γ P)

structure Prices (γ P I K : ℝ) : Prop where
  positive : 0 < K
  base : Morrey.price γ + I ≤ K
  step : K + 2*(Morrey.price γ+1) ≤ K*2^(exponent γ P)

theorem prices (γ P I : ℝ) (h : 0 < exponent γ P) : ∃ K, Prices γ P I K := by
  let B := Morrey.price γ
  have hd := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) h)
  let K := max (max (B + I) 1) (2*(B+1)/(2^(exponent γ P)-1))
  have hh : 2*(B+1) ≤ K*(2^(exponent γ P)-1) :=
    (div_le_iff₀ hd).mp (le_max_right _ _)
  exact ⟨K,one_pos.trans_le ((le_max_right _ _).trans (le_max_left _ _)),
    (le_max_left _ _).trans (le_max_left _ _),by unfold B at hh; linarith only [hh]⟩

theorem rate_pos (γ P : ℝ) (hK : 0 < K) (hX : 0 < X) (hM : 0 < M) :
    0 < rate γ P K X M := by unfold rate; positivity

theorem price_estimate (hγ : VerySoft γ) (hM : 0 < M) (hX : 0 < X) (P : ℝ) :
    HighTail.price γ (M/2) (X*M^(1-P)) ≤
      2*(Morrey.price γ+1)*X^(index γ)*M^(exponent γ P) := by
  have hn := Morrey.price_nonneg γ
  have ht : 0 ≤ -γ/3 := by linarith only [hγ.2]
  have hi := Real.rpow_le_rpow (by positivity : 0 ≤ M/2) (half_le_self hM.le) ht
  unfold HighTail.price
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi
    (show 0 ≤ (X*M^(1-P))^(1+γ/3) by positivity))
    (show 0 ≤ 2*(Morrey.price γ+1) by positivity)).trans_eq ?_
  rw [Real.mul_rpow hX.le (by positivity),← Real.rpow_mul hM.le,
    show exponent γ P = -γ/3+(1-P)*(1+γ/3) by unfold exponent index; ring,
    Real.rpow_add hM,index]
  ring

theorem Prices.rise (h : Prices γ P I K) (hγ : VerySoft γ) (hM : 0 < M) (hX : 0 < X) :
    rate γ P K X M + HighTail.price γ (M/2) (X*M^(1-P)) ≤ rate γ P K X (2*M) := by
  refine (add_le_add_left (price_estimate hγ hM hX P) _).trans ?_
  have he := mul_le_mul_of_nonneg_right h.step
    (show 0 ≤ X^(index γ)*M^(exponent γ P) by positivity)
  unfold rate
  rw [Real.mul_rpow (by norm_num) hM.le]
  linarith only [he]

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
