import FengWangKac.BoltzmannRightPeakCompare

/-! # Interpolation of the selected mass estimate with the global Hardy bound -/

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

def localPrice (f : Velocity → ℝ) (A q : ℝ) := max (π*4/3)
  (max (unitSize f * factor A) (exp 1*unitSize f*(factor A)^q))

theorem localPrice_ge (f : Velocity → ℝ) (A q : ℝ) :
    π*4/3 ≤ localPrice f A q := le_max_left _ _

theorem localPrice_pos (f : Velocity → ℝ) (A q : ℝ) :
    0 < localPrice f A q := lt_of_lt_of_le (by positivity) (localPrice_ge _ _ _)

theorem interpolate (P₂ : Powers γ ν₀ A) (hg : PositiveDensity g)
    (hR : 0 < R) (hx : 0 < X)
    (hy : massRatio f g w R ∈ Icc (0:ℝ) 1)
    (h : massRatio f g w R ≤ factor A * X * (max 1 (R/r))^P₂.p) :
    (∫ v in closedBall w R, g v) ≤
      localPrice f A P₂.q * X^P₂.q * R^2 * (max 1 (R/r))^(P₂.p*P₂.q) := by
  have hq := P₂.pos.trans P₂.high
  have hw : massRatio f g w R ≤ (massRatio f g w R)^P₂.q := by
    rcases hy.1.eq_or_lt with hz|hz
    · rw [← hz,Real.zero_rpow hq.ne']
    simpa using Real.rpow_le_rpow_of_exponent_ge hz hy.2 P₂.qsub.le
  have hf := factor_pos A
  have hu := unit_pos f
  have h' := hw.trans (Real.rpow_le_rpow hy.1 h hq.le)
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hf.le hx.le,
    ← Real.rpow_mul (by positivity : 0 ≤ max 1 (R/r))] at h'
  have he := Backward.mass_le hg hR le_rfl w
  rw [Morrey.mass,Morrey.localPart,integral_indicator measurableSet_closedBall,
    ratio_id f g w hR] at he
  have ht : exp 1*unitSize f*factor A^P₂.q ≤ localPrice f A P₂.q :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine he.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' hu.le)
      (sq_nonneg _)) (exp_pos _).le).trans ?_)
  calc
    _ = exp 1*unitSize f*factor A^P₂.q * X^P₂.q * R^2 * (max 1 (R/r))^(P₂.p*P₂.q) := by ring
    _ ≤ _ := by gcongr

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
