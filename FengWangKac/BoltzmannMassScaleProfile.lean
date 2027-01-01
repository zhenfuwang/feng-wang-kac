import FengWangKac.BoltzmannMassLeftClosed
import FengWangKac.BoltzmannLogPeakGlobal

/-! # From exponential averages to a dyadic time integrand -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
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
namespace MorreyTest
open LogPeak
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

def Concentration (g : Velocity → ℝ) (a C Z : ℝ) : Prop :=
  ∀ R ∈ Ioc (0:ℝ) 1, ∀ w, exp 1 * Backward.average g w R ≤ C*(Z*R)^a*R^2

theorem scale (hd : 0 < C) (ha : 0 < A) (hα : 0 < a) (hb : A < a*b₁) (hz : 0 < Z) (hx : 0 < X)
    (hR : R ∈ Icc (MassTime.radius (n+1)) (MassTime.radius n))
    (hc : X ≤ C) (he : X ≤ C * (Z*R)^a) :
    X^b₁/R^A ≤ (C^b₁ * increasing A) * LogPeak.profile (increasing A) (decreasing A (a*b₁)) (Z^(a*b₁)) n := by
  have hr := (radius_pos _).trans_le hR.1
  have hi := increasing_gt ha
  have hp := pos_of_mul_pos_right (ha.trans hb) hα.le
  rw [LogPeak.profile,mul_min_of_nonneg _ _ (by unfold increasing; positivity : 0 ≤ C^b₁*increasing A)]
  apply le_min
  · refine (div_le_div₀ (by positivity : 0 ≤ C^b₁)
      (Real.rpow_le_rpow hx.le hc hp.le)
      (Real.rpow_pos_of_pos (radius_pos (n+1)) A)
      (Real.rpow_le_rpow (radius_pos _).le hR.1 ha.le)).trans_eq ?_
    rw [div_eq_mul_inv,radius_inc,pow_succ]
    ring
  refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow hx.le he hp.le)
    (by positivity : 0 ≤ R^A)).trans ?_
  rw [Real.mul_rpow hd.le (by positivity),← Real.rpow_mul (by positivity : 0 ≤ Z*R),Real.mul_rpow hz.le hr.le,
    ← mul_assoc,mul_div_assoc,← Real.rpow_sub hr,← radius_dec,mul_assoc]
  have hh : C^b₁ ≤ (C^b₁ * increasing A) := le_mul_of_one_le_right (by positivity) hi.le
  exact mul_le_mul hh (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr.le hR.2 (sub_pos.mpr hb).le) (by positivity))
    (by positivity) (by unfold increasing; positivity)

end MorreyTest
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
