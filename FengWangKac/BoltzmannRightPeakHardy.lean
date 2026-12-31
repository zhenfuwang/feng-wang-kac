import FengWangKac.BoltzmannRightPeakPowers

/-! # Normalizing the exponential average by Hardy's inequality -/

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
variable {P₂ : Powers γ ν₀ A}

def unitSize (f : Velocity → ℝ) := max 1 (2*Fisher.information f)

theorem unit_one (f : Velocity → ℝ) : 1 ≤ unitSize f := le_max_left _ _

theorem unit_pos (f : Velocity → ℝ) : 0 < unitSize f := one_pos.trans_le (unit_one _)

theorem probe_le_inverse (hr : 0 < r) (hv : v ≠ w) :
    Backward.probe w r v ≤ 2*r^2*inverse (v-w) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have hh := Real.pow_div_factorial_le_exp (‖v-w‖/r) (by positivity) 2
  norm_num [Nat.factorial] at hh
  rw [Backward.probe,neg_div,Real.exp_neg,inverse]
  rw [← one_div]
  refine (one_div_le_one_div_of_le (by positivity) hh |>.trans_eq ?_)
  field_simp

theorem average_ceiling (hl : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 < r) (w : Velocity) :
    Backward.average (u t) w r ≤ unitSize f*r^2 := by
  have hf := hl.density t ht
  have he := (inverse_of_limit hl ht w).scale (by positivity : 0 ≤ 2*r^2)
  refine (integral_mono_ae (Backward.average_int hr hf.integrable w) he.integrable ?_).trans
    (he.le.trans ?_)
  · filter_upwards [LocalMass.Kato.InteriorTrace.off_center w] with v hv
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (probe_le_inverse hr hv) (hf.nonneg v)
  exact (show 2*r^2*Fisher.information f = (2*Fisher.information f)*r^2 by ring).trans_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem average_nonneg (hf : Density f) (w : Velocity) (r : ℝ) :
    0 ≤ Backward.average f w r :=
  integral_nonneg fun v => mul_nonneg (Backward.probe_pos w r v).le (hf.nonneg _)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
