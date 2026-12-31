import FengWangKac.BoltzmannRightPeakIntegral

/-! # Distribution bounds for a scaled inverse distance -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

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

def field (ℓ : ℝ) (w v : Velocity) := ℓ / ‖v-w‖

theorem field_nn (hℓ : 0 < ℓ) (w v : Velocity) : 0 ≤ field ℓ w v :=
  div_nonneg hℓ.le (norm_nonneg _)

theorem field_meas (ℓ : ℝ) (w : Velocity) : Measurable (field ℓ w) :=
  measurable_const.div (measurable_id.sub measurable_const).norm

theorem field_bound (hf : Density f) (hℓ : 0 < ℓ) (hL : 0 < L) (w : Velocity) :
    above volume (field ℓ w) f L ≤ ∫ v in closedBall w (ℓ/L), f v := by
  refine setIntegral_mono_set hf.integrable.integrableOn
    (ae_of_all _ fun v => hf.nonneg v) (Eventually.of_forall fun v hv => ?_)
  change L < ℓ/‖v-w‖ at hv
  change v ∈ closedBall w (ℓ/L)
  rw [mem_closedBall,dist_eq_norm,le_div_iff₀' hL]
  rcases (norm_nonneg (v-w)).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact hℓ.le
  exact ((lt_div_iff₀ h).mp hv).le

theorem field_large (hf : Density f) (hℓ : 0 < ℓ) (hX : 0 < X)
    (h : ∀ᵐ v ∂volume, f v ≤ X/ℓ)
    (hC : π*4/3 ≤ C) (hL : 0 < L) (w : Velocity) :
    above volume (field ℓ w) f L ≤ C*X*ℓ^2*L^(-(3:ℝ)) := by
  have hh := integral_mono_ae (hf.integrable.integrableOn (s := closedBall w (ℓ/L)))
    (integrableOn_const (C := X/ℓ) measure_closedBall_lt_top.ne) (ae_restrict_of_ae h)
  rw [setIntegral_const,smul_eq_mul,volume_velocity_ball w (div_pos hℓ hL).le] at hh
  refine ((field_bound hf hℓ hL w).trans hh).trans ?_
  rw [Real.rpow_neg hL.le,Real.rpow_ofNat]
  calc
    _ = π*4/3*X*ℓ^2*(L^3)⁻¹ := by field_simp
    _ ≤ _ := by gcongr

theorem field_small (hf : Density f) (hℓ : 0 < ℓ) (hr : ℓ ≤ r) (hX : 0 < X)
    (hC : 0 ≤ C) (ha : 0 ≤ α)
    (h : ∀ R > 0, (∫ v in closedBall w R, f v) ≤
      C*X*R^2*(max 1 (R/r))^α) (hL : L ∈ Ioc (0:ℝ) 1) :
    above volume (field ℓ w) f L ≤ C*X*ℓ^2*L^(-(2+α)) := by
  have hp := hL.1
  have hr' := hℓ.trans_le hr
  have hh : max 1 (ℓ/L/r) ≤ L⁻¹ := by
    rw [← one_div,div_right_comm]
    exact max_le ((le_div_iff₀ hp).mpr (by simpa using hL.2))
      (div_le_div_of_nonneg_right ((div_le_one hr').mpr hr) hp.le)
  refine ((field_bound hf hℓ hp w).trans (h _ (div_pos hℓ hp))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (zero_le_one.trans (le_max_left _ _)) hh ha) (by positivity : 0 ≤ C*X*(ℓ/L)^2)).trans_eq ?_
  rw [Real.inv_rpow hp.le,Real.rpow_neg hp.le,Real.rpow_add hp,Real.rpow_two]
  field_simp

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
