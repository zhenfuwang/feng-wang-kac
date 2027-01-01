import FengWangKac.BoltzmannThermalTailChaos
import FengWangKac.BoltzmannSharpPeakDrift

/-! # A polynomial velocity weight from a mass exponent with room -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling
open ThermalTail
open HighTail (index index_mem)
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
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}

theorem interpolate (hr : 0 < r) (hr' : r ≤ 1) (hz : 0 < z) (hm : 0 ≤ m)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hn : α ≤ (m₀-α)*n)
    (hu : m ≤ K*r^m₀) (hw : z^(n+1)*m ≤ B) :
    z*m ≤ (K+B)*r^α := by
  have hr₀ : 0 < r^α := by positivity
  rw [add_mul]
  rcases le_total (z*r^(m₀-α)) 1 with h|h
  · refine le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left hu hz.le).trans ?_) (by positivity)
    rw [Real.rpow_sub hr,← mul_div_assoc,div_le_iff₀ hr₀,one_mul] at h
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h hK
  have hv : 1 ≤ z^n*r^α := by
    refine (one_le_pow₀ (n := n) h).trans ?_
    rw [mul_pow,← Real.rpow_mul_natCast hr.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr' hn)
      (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ((le_mul_of_one_le_right
      (mul_nonneg hz.le hm) hv).trans ?_)
  exact le_trans (le_of_eq (by rw [pow_succ]; ring))
    (mul_le_mul_of_nonneg_right hw hr₀.le)

theorem moment_mass (hf : LogSlice f c C a A L) (hr : r ≤ 1)
    (hw : Expected volume (Relaxation.weight n f) B) (v : Velocity) :
    bracket v^n * Morrey.mass v r f ≤ 2^n*B := by
  rw [Morrey.mass,← integral_const_mul]
  refine ((hw.scale (show (0:ℝ) ≤ 2^n by positivity)).mono
    (P := fun w => bracket v ^ n * Morrey.localPart v r f w)
    (measurable_const.mul (Morrey.local_measurable hf.continuous v r))
    (fun w => mul_nonneg (pow_nonneg (bracket_pos v).le _)
      (Morrey.local_nonneg hf.density v r w)) ?_).le
  intro w
  dsimp only
  have hb := bracket_pos w
  have hp := hf.density.pos w
  unfold Morrey.localPart Relaxation.weight
  by_cases hh : w ∈ closedBall v r
  · rw [indicator_of_mem hh,← mul_assoc,← mul_pow]
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hh
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos v).le
      (by linarith only [bracket_le_dist_add v w,hh,hr,bracket_ge_one w]) _) hp.le
  rw [indicator_of_notMem hh,mul_zero]
  positivity

end BalanceTail.Cooling
end FengWangKac.Boltzmann.Continuation.Viscosity
