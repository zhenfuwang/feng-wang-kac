import FengWangKac.BoltzmannRadialTraceAverage

/-! # Hardy control of the pair energy at the inverse cube power -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

open TimeScore

theorem inverse_cube (z : ℝ) (hz : 0 ≤ z) :
    z^(-3:ℝ) * z = (z^2)⁻¹ := by
  rcases eq_or_lt_of_le hz with he|hp
  · simp [← he]
  rw [Real.rpow_neg hp.le,Real.rpow_ofNat]
  field_simp

theorem cube_leg (hf : LogSlice f c C a A L) (hi : information f ≤ H) :
    Expected volume (fun p => speed p ^ (-3:ℝ) * TimeScore.leg (energyDensity (amplitude f)) f p)
      (H*(H/4)) := by
  rw [Measure.volume_eq_prod]
  have hg := energy_control hf hi
  have hH : 0 ≤ H := (RightPeak.info_nn _).trans hi
  refine Fisher.Temporal.joint ((continuous_speed.measurable.pow_const _).mul
    (leg_measurable hg.meas hf.continuous.measurable)) (fun p =>
      mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (leg_nonneg hg.nn hf.density p))
    (hg.avg.scale hH) (ae_of_all _ fun v => ?_)
  rw [mul_comm]
  have he := (inverse_of_slice hf hi v).scale (hg.nn v)
  convert he using 1
  funext w
  simp only [TimeScore.leg,← mul_assoc,inverse_cube _ (speed_nonneg _)]
  simp only [speed,relative,inverse,norm_sub_rev v w]
  ring

theorem cube_bound (hf : LogSlice f c C a A L) (hi : information f ≤ H) :
    Expected volume (fun p => speed p ^ (-3:ℝ) * actionDensity f p) (H^2) := by
  have hh := cube_leg hf hi
  rw [Measure.volume_eq_prod] at hh ⊢
  have hv := hh.add (Fisher.Temporal.reverse hh)
  simp only [actionDensity,mul_add]
  simp only [speed_swap] at hv
  exact hv.trans (by nlinarith)

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
