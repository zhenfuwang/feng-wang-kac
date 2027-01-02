import FengWangKac.BoltzmannRightPowerPuncture

/-! # Extracting the polynomial rate from the spatial pressure obstruction -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightPower
open RightEnd
variable {b₁ b₂ R₁ R₂ K₂ : ℝ}
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

theorem log_equiv (hα : 0 < α) (hq : 0 < q) (hP : 0 < P) :
    ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      1+P*(c*(n:ℝ)^(α*q)) ≤ ((-Real.log (MassTime.radius n))^α)^q := by
  let b := (-Real.log (1/2))^(α*q)
  have hx : 0 < -Real.log (1/2) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hb : 0 < b := Real.rpow_pos_of_pos hx _
  refine ⟨b/2/P,by positivity,?_⟩
  have ht := (tendsto_rpow_atTop (mul_pos hα hq)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (2/b)),log_size] with n hn hl
  change 2/b ≤ (n:ℝ)^(α*q) at hn
  rw [div_le_iff₀' hb] at hn
  rw [← Real.rpow_mul hl.1.le,MassTime.radius,Real.log_pow,← mul_neg,
    Real.mul_rpow (Nat.cast_nonneg _) hx.le,← mul_assoc P,mul_div_cancel₀ _ hP.ne']
  change 1 + b/2*(n:ℝ)^(α*q) ≤ (n:ℝ)^(α*q)*b
  linarith only [hn]

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
