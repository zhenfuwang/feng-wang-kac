import FengWangKac.BoltzmannEntropyTimeSeedTangent
import FengWangKac.BoltzmannEntropyTimeSeedSmooth

/-! # Square distance tested against the smoothed entropy slope -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropySeed
open Relaxation EntropyCompact Comparison
open Appendix.ClassicalUpgrade Fluctuation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem compare (hx : 0 < X) (hy : 0 < Y) (hX : X ≤ M) (hY : Y ≤ M)
    (hd : 0 < δ) (Z : ℝ) :
    (Y-X)^2 ≤ 4*M * (((log Y*Y-log X*X) - (slope δ Z*Y-slope δ Z*X)) +
      2*√δ*√Y + (2*M*δ⁻¹)*|Z-X|) := by
  have hm := hx.trans_le hX
  refine (to_square hx hy hX hY).trans (mul_le_mul_of_nonneg_left
    ((tangent hx hy hd).trans ?_) (by positivity))
  have hu : |Y-X| ≤ 2*M := abs_le.mpr ⟨by linarith,by linarith⟩
  have he := (le_abs_self ((slope δ Z-slope δ X)*(Y-X))).trans
    ((abs_mul _ _).le.trans (mul_le_mul (slope_lip hd Z X) hu (abs_nonneg _) (by positivity)))
  linarith only [he]

theorem probe (hf : PositiveDensity f) (hu : ∀ v, f v ≤ M)
    (hd : 0 < δ) (hr : 0 < r) (hL : 0 < B)
    (hh : ∀ v w, |blur r f v - blur r f w| ≤ B * dist v w) :
    Comparison.Probe (fun v => slope δ (blur r f v)) (δ⁻¹*B) ∧
      ∀ v, ‖slope δ (blur r f v)‖ ≤ 1+|log δ|+|log (max M δ)| := by
  constructor
  · refine ⟨?_,by positivity,fun v w => (slope_lip hd _ _).trans ?_⟩
    · have := (blur_continuous hf hr).measurable
      unfold slope
      fun_prop
    rw [mul_assoc,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hh _ _) (by positivity)
  intro v
  have h₁ := Real.log_le_log hd (le_max_right (blur r f v) δ)
  have h₂ := Real.log_le_log (hd.trans_le (le_max_right (blur r f v) δ))
    (max_le_max (blur_cap hf hu hr v) le_rfl)
  rw [slope,Real.norm_eq_abs,abs_le]
  constructor
  · linarith [neg_le_abs (log δ),abs_nonneg (log (max M δ))]
  linarith [le_abs_self (log (max M δ)),abs_nonneg (log δ)]

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
