import FengWangKac.BoltzmannRightCostBound

/-! # From a Riesz potential to an exponential test at every radius -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightCost
open MassTime
open RightPeak CapMass LocalMass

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
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
variable {F₂ : ℝ → ℝ} {z₂ β₁' σ₁' γ₃ : ℝ}

theorem probe_bound (hr : 0 < r) (hv : v ≠ w) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    Backward.probe w r v ≤ 6*(r^2*r^δ)*‖v-w‖^(-(2+δ)) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have hs := div_pos hp hr
  have he : (‖v-w‖/r)^(2+δ) / 6 ≤ exp (‖v-w‖/r) := by
    rcases le_total (‖v-w‖/r) 1 with h|h
    · have hh := Real.rpow_le_one hs.le h (by linarith [hδ.1] : 0 ≤ 2+δ)
      linarith only [hh,Real.one_le_exp hs.le]
    have hh := Real.rpow_le_rpow_of_exponent_le h (by linarith [hδ.2] : 2+δ ≤ (3:ℝ))
    have hz := Real.pow_div_factorial_le_exp (‖v-w‖/r) hs.le 3
    norm_num [Nat.factorial] at hh hz
    linarith only [hh,hz]
  rw [Backward.probe,neg_div,Real.exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (by positivity) he).trans_eq ?_
  rw [Real.div_rpow hp.le hr.le,Real.rpow_add hr,Real.rpow_two,Real.rpow_neg hp.le]
  field_simp

theorem average_bound (hf : Viscosity.Density f) (hr : 0 < r)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hw : Expected volume (weightedMass f w δ) B) :
    exp 1 * Backward.average f w r ≤ B * (6*exp 1) * (r^2*r^δ) := by
  have hh := hw.scale (by positivity : 0 ≤ 6*(r^2*r^δ))
  refine le_trans (mul_le_mul_of_nonneg_left
    ((integral_mono_ae (Backward.average_int hr hf.integrable w) hh.integrable ?_).trans hh.le)
    (exp_pos _).le) (le_of_eq (by ring))
  filter_upwards [LocalMass.Kato.InteriorTrace.off_center w] with v hv
  exact (mul_le_mul_of_nonneg_right (probe_bound hr hv hδ)
    (hf.nonneg v)).trans_eq (by unfold weightedMass; ring)

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
