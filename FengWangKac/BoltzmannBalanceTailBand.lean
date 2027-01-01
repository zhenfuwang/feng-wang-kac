import FengWangKac.BoltzmannBalanceTailOrders
import FengWangKac.BoltzmannBalanceTailDamping

/-! # Fitting the angular window and discarding the far velocity tail -/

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

theorem Orders.fit (h : Orders γ ν₀ P G₀ k₀ ε n) :
    ∀ᶠ M : ℝ in atTop, 2*M^(-k₀) ≤ π/2 := by
  filter_upwards [powers (neg_lt_zero.mpr h.angle) (half_pos pi_pos) 2] with M hM
  simpa only [Real.rpow_zero,mul_one] using hM.le

theorem Orders.volume (h : Orders γ ν₀ P G₀ k₀ ε n) (hR : 0 < R) :
    ∀ᶠ M : ℝ in atTop, ∀ X ≤ M^G₀, 256*R*(2^P*X*M^(-P)) ≤ (M^(-k₀))^3 := by
  have ha : G₀+ -P < -k₀*3 := by linarith only [h.narrow]
  filter_upwards [powers ha one_pos (256*R*2^P),eventually_gt_atTop 0] with M hM hm
  intro X hX
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ (2:ℝ)^P))
    (show 0 ≤ M^(-P) by positivity)) (by positivity : 0 ≤ 256*R)) ?_
  rw [Real.rpow_add hm,one_mul] at hM
  rw [← Real.rpow_mul_natCast hm.le]
  push_cast
  linarith only [hM]

theorem Orders.far (h : Orders γ ν₀ P G₀ k₀ ε n) (B : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ X ≥ (1:ℝ), ((M^ε)^n)⁻¹*B ≤ X*M^(1-P)/2 := by
  have ha : -(ε*(n:ℝ)) < 1-P := by linarith only [h.moment]
  filter_upwards [powers ha (half_pos one_pos) B,eventually_gt_atTop 0] with M hM hm
  intro X hX
  rw [← Real.rpow_mul_natCast hm.le,← Real.rpow_neg hm.le]
  linarith only [hM,mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ M^(1-P))]

open HighTail (index index_mem)

theorem control_rate (hγ : VerySoft γ) (hM : 0 < M) (hK : 0 < K)
    (hX : 0 ≤ X) (hu : X ≤ M^G₀) (P : ℝ) :
    rate γ P K X M ≤ K*M^(timePower γ P G₀) := by
  have hh := Real.rpow_le_rpow hX hu (index_mem hγ).1.le
  rw [← Real.rpow_mul hM.le] at hh
  unfold rate timePower
  rw [Real.rpow_add hM]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hK.le)
    (show 0 ≤ M^(exponent γ P) by positivity)).trans_eq (by ring)

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
