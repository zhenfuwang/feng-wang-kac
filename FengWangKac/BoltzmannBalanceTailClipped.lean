import FengWangKac.BoltzmannBalanceTailRates

/-! # Controlling the potential up to twice the observed height -/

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

theorem Prices.base_estimate (h : Prices γ P I K) (hγ : VerySoft γ) (hP : 3 ≤ P)
    (hX : 1 ≤ X) (hM : 0 < M) (hu : M ≤ 1) :
    Superlevel.coefficient γ I M ≤ rate γ P K X M := by
  have hx := one_pos.trans_le hX
  have he : exponent γ P ≤ -2-γ := by
    have hz := mul_le_mul_of_nonneg_right hP (index_mem hγ).1.le
    unfold exponent index
    unfold index at hz
    linarith only [hz]
  have hn := Morrey.price_nonneg γ
  unfold Superlevel.coefficient rate
  exact mul_le_mul (h.base.trans (le_mul_of_one_le_right h.positive.le
    (Real.one_le_rpow hX (index_mem hγ).1.le)))
    (Real.rpow_le_rpow_of_exponent_ge hM hu he) (by positivity)
    (mul_nonneg h.positive.le (by positivity))

theorem Prices.small (h : Prices γ P I K) (hγ : VerySoft γ) (hP : 3 ≤ P)
    (hf : Density f) (hi : InverseBound f I)
    (hX : 1 ≤ X) (hM : 0 < M) (hu : M ≤ 1) :
    CappedLoss.Bound f γ M (rate γ P K X M) := by
  intro v
  exact (clipped hf hi hγ hM (hf.measurable.min measurable_const)
    (fun v => le_min (hf.nonneg v) hM.le) (fun _ => min_le_left _ _)
    (fun _ => min_le_right _ _) v).trans (h.base_estimate hγ hP hX hM hu)

theorem Prices.double (h : Prices γ P I K) (hγ : VerySoft γ)
    (hf : Density f) (hX : 0 < X) (hM : 0 < M)
    (hc : CappedLoss.Bound f γ M (rate γ P K X M)) (ht : tail M f ≤ X*M^(1-P)) :
    CappedLoss.Bound f γ (2*M) (rate γ P K X (2*M)) := by
  have he : 2*(M/2) = M := by ring
  have hv : CappedLoss.Bound f γ (2*(M/2)) (rate γ P K X M) := by rwa [he]
  have hu : tail (2*(M/2)) f ≤ 2*(X*M^(1-P)) := by
    rw [he]
    exact ht.trans (le_mul_of_one_le_left (by positivity) one_le_two)
  have hd := HighTail.raise hf hγ (half_pos hM) hv hu
  rw [he] at hd
  exact fun v => (hd v).trans (h.rise hγ hM hX)

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
