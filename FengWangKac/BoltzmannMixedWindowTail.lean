import FengWangKac.BoltzmannMixedWindowWeighted

/-! # Uniform decay of weighted distribution tails near each regular time -/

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

theorem tail_price (hf : Density g) (hg : ∀ᵐ v ∂volume, g v ≤ L)
    (hL : 0 < L) (hM : 0 < M) (hp : 0 < p₁) (hn : α*(p₁+1) ≤ (n:ℝ))
    (hh : Expected volume (Relaxation.weight n g) Z) :
    M^p₁*volume.real (high g α M) ≤ L^p₁*Z/M := by
  let Y := M^(p₁+1)/L^p₁
  have hy : 0 < Y := by unfold Y; positivity
  have hx : high g α M ≤ᵐ[volume] {v | Y ≤ Relaxation.weight n g v} := by
    filter_upwards [hg] with v hv h
    have ht := hf.nonneg v
    have hb := bracket_pos v
    have ha := Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) hn
    rw [Real.rpow_natCast] at ha
    apply (div_le_iff₀ (by positivity : 0 < L^p₁)).mpr
    apply (Real.rpow_le_rpow hM.le (le_of_lt h) (by positivity : 0 ≤ p₁+1)).trans
    rw [Real.mul_rpow (by positivity) ht,← Real.rpow_mul hb.le,Real.rpow_add_one' ht
      (by positivity : p₁+1 ≠ 0)]
    unfold Relaxation.weight
    have hu := Real.rpow_le_rpow ht hv hp.le
    rw [mul_comm (g v ^ p₁),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ha ht) hu (by positivity) (by positivity)
  have hm := hh.integrable.measure_ge_lt_top hy
  have hk := ENNReal.toReal_mono hm.ne (measure_mono_ae hx)
  have he := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun v =>
    mul_nonneg (pow_nonneg (bracket_pos v).le n) (hf.nonneg v))) hh.integrable Y).trans hh.le
  have hd := (mul_le_mul_of_nonneg_left hk hy.le).trans he
  change Y*volume.real (high g α M) ≤ Z at hd
  rw [show Y = M^p₁*M/L^p₁ by unfold Y; rw [Real.rpow_add_one hM.ne']] at hd
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hd
  rw [le_div_iff₀ hM]
  linarith only [hd]

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
