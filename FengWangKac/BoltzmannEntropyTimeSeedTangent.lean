import FengWangKac.BoltzmannEntropyTimeSeedChange
import FengWangKac.BoltzmannRootGap

/-! # Entropy comparison with a logarithmic tangent bounded from below -/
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

def slope (δ X : ℝ) := 1+log (max X δ)

theorem tangent (hx : 0 < X) (hy : 0 < Y) (hd : 0 < δ) :
    rootGap Y X ≤ log Y*Y-log X*X - slope δ X*(Y-X) + 2*√δ*√Y := by
  have he (Z : ℝ) (hz : 0 < Z) :
      Y + Z - 2*√Z*√Y ≤ Y*(log Y-log Z)-Y+Z := by
    have h := gap_le hy.le hz.le (fun h => (hz.ne' h).elim)
    rw [rootGap,sub_sq,Real.sq_sqrt hy.le,Real.sq_sqrt hz.le,ell,Real.log_div hy.ne' hz.ne'] at h
    linarith only [h]
  rw [rootGap,sub_sq,Real.sq_sqrt hy.le,Real.sq_sqrt hx.le,slope]
  rcases le_total δ X with h|h
  · rw [max_eq_left h]
    linarith only [he X hx,show 0 ≤ 2*√δ*√Y by positivity]
  rw [max_eq_right h]
  linarith only [he δ hd,mul_le_mul_of_nonneg_right (Real.log_le_log hx h) hx.le,
    show 0 ≤ 2*√X*√Y by positivity]

theorem to_square (hx : 0 < X) (hy : 0 < Y) (hX : X ≤ M) (hY : Y ≤ M) :
    (Y-X)^2 ≤ 4*M*rootGap Y X := by
  have h : (√Y+√X)^2 ≤ 4*M := by
    nlinarith only [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,hX,hY,sq_nonneg (√Y-√X)]
  calc
    _ = (√Y+√X)^2 * rootGap Y X := by
      rw [rootGap,← mul_pow,← sq_sub_sq,Real.sq_sqrt hy.le,Real.sq_sqrt hx.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (gap_nonneg _ _)

theorem slope_diff (hd : 0 < δ) (X Y : ℝ) :
    slope δ X-slope δ Y ≤ δ⁻¹*|X-Y| := by
  let A := max X δ
  let B := max Y δ
  have ha : 0 < A := hd.trans_le (le_max_right _ _)
  have hb : 0 < B := hd.trans_le (le_max_right _ _)
  rw [slope,slope,add_sub_add_left_eq_sub,← Real.log_div ha.ne' hb.ne',← div_eq_inv_mul]
  refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
  change A/B - 1 ≤ _
  rw [← div_self hb.ne',← sub_div]
  refine div_le_div₀ (abs_nonneg _) ?_ hd (le_max_right _ _)
  unfold A B
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [le_abs_self (X-Y),le_max_left Y δ])
    (le_add_of_nonneg_of_le (abs_nonneg _) (le_max_right _ _))

theorem slope_lip (hd : 0 < δ) (X Y : ℝ) :
    |slope δ X-slope δ Y| ≤ δ⁻¹*|X-Y| := by
  refine abs_le.mpr ⟨?_,slope_diff hd X Y⟩
  have h := slope_diff hd Y X
  rw [abs_sub_comm] at h
  linarith only [h]

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
