import FengWangKac.BoltzmannMassScaleLog
import FengWangKac.BoltzmannBalanceTailDistribution

/-! # A distribution bound only above the time-dependent density cutoff -/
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

open Superlevel

def High (g : Velocity → ℝ) (p Z : ℝ) :=
  ∀ L ≥ Z, L^p * volume.real {v | L < g v} ≤ Z^(p-3)

theorem average_excess (hf : Density g) (hL : 0 < L) (hr : 0 < R) (w : Velocity) :
    Backward.average g w R ≤ L*(R^3*Packets.radialMass 0)+tail L g := by
  have hi : Expected volume (Superlevel.excess L g) (tail L g) :=
    ⟨excess_int hf hL.le,le_rfl⟩
  have he := ((Backward.volume_estimate hr w).scale hL.le).add hi
  refine (integral_mono (Backward.average_int hr hf.integrable w) he.integrable ?_).trans he.le
  intro v
  have h₁ := Backward.probe_le hr w v
  have h₂ := Backward.probe_pos w R v
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Superlevel.excess_nn L g v)
  have h₄ := mul_le_mul_of_nonneg_right
    (show g v-L ≤ Superlevel.excess L g v by exact le_max_left _ _) h₂.le
  linarith only [h₃,h₄]

theorem relative_power (hz : 0 < Z) (hr : 0 < R)
    (he : a*P = P-3) :
    Z^(P-3) * ((Z*R)^a/R)^(1-P) = (Z*R)^a * R^2 := by
  have hp : 0 < Z*R := mul_pos hz hr
  have h₁ : ((Z*R)^a/R)^P = Z^(P-3)/R^3 := by
    rw [Real.div_rpow (by positivity) hr.le,← Real.rpow_mul hp.le,he,
      Real.mul_rpow hz.le hr.le,Real.rpow_sub hr,show R^(3:ℝ) = R^3 by norm_num]
    field_simp
  rw [Real.rpow_sub (by positivity : 0 < (Z*R)^a/R),Real.rpow_one,h₁]
  field_simp

end MorreyTest
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
