import FengWangKac.BoltzmannRightPeakVelocity

/-! # Estimating the singular collision frequency by a stopping scale -/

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

def spatial (C α θ : ℝ) := price (2+α) (2+θ) 3*C

theorem spatial_pos (hC : 0 < C) (ha : α < θ) (ht : θ < 1) : 0 < spatial C α θ :=
  mul_pos (price_pos (by linarith) (by linarith)) hC

theorem velocity (hf : Density f) (hℓ : 0 < ℓ) (hr : ℓ ≤ r) (hX : 0 < X)
    (hC : π*4/3 ≤ C) (ha : 0 ≤ α) (ha' : α < θ) (ht : θ < 1)
    (h : ∀ R > 0, (∫ v in closedBall w R, f v) ≤ C*X*R^2*(max 1 (R/r))^α)
    (hZ : ∀ᵐ v ∂volume, f v ≤ X/ℓ) :
    Expected volume (fun v => speed (w,v)^(-(2+θ))*f v) (spatial C α θ*X*ℓ^(-θ)) := by
  have hc := lt_of_lt_of_le (by positivity : 0 < π*4/3) hC
  have hp := power (field_meas ℓ w) (field_nn hℓ w) hf.integrable hf.nonneg
    (by linarith : 0 < 2+θ) (by positivity : 0 ≤ C*X*ℓ^2)
    (by linarith : 2+α < 2+θ) (by linarith : 2+θ < 3)
    (fun _ hL => field_small hf hℓ hr hX hc.le ha h hL)
    (fun _ hL => field_large hf hℓ hX hZ hC (one_pos.trans_le hL) w)
  have he (v : Velocity) :
      ℓ^(-(2+θ)) * ((field ℓ w v)^(2+θ) * f v) = speed (w,v)^(-(2+θ))*f v := by
    change _ = ‖w-v‖^(-(2+θ))*f v
    rw [field,norm_sub_rev w v,Real.div_rpow hℓ.le (norm_nonneg _),
      Real.rpow_neg hℓ.le,Real.rpow_neg (norm_nonneg _)]
    have hz : 0 < ℓ^(2+θ) := by positivity
    rw [div_eq_mul_inv,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hz.ne',one_mul]
  have hh := hp.scale (by positivity : 0 ≤ ℓ^(-(2+θ)))
  simp_rw [he] at hh
  refine hh.trans (le_of_eq ?_)
  rw [show -(2+θ) = -2 + -θ by ring,Real.rpow_add hℓ,
    Real.rpow_neg hℓ.le,Real.rpow_two,spatial]
  field_simp

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
