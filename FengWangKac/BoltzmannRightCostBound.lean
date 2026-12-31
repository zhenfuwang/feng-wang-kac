import FengWangKac.BoltzmannMassTimeGlobal
import FengWangKac.BoltzmannWeightedRieszTime

/-! # Time budgets only on the intervals dictated by the scale -/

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

/-- A bound on the total time for which a cap is large. The multiplier
can depend on the initial time and the end of the interval. -/
def Watch (u : ℝ → Velocity → ℝ) (s T δ α C : ℝ) : Prop :=
  ∀ d ∈ Ioc (0:ℝ) (T-s), ∀ R ∈ Ioc (0:ℝ) 1,
    ∀ τ H X : ℝ, s ≤ τ → 0 < H → τ+H ≤ s+d → 0 < X →
    (∀ t ∈ Icc τ (τ+H), ∃ w, X*R^2 ≤ exp 1*Backward.average (u t) w R) →
    H*X ≤ C*R^δ*d^α

theorem split_duration (hM : 0 < M) (hR : 0 < R) (hh : 0 < H) (ht : H ≤ T)
    (hx : 0 < X) (hb : b₁ ∈ Ioo (0:ℝ) 1)
    (h : H*X ≤ M*R^δ) :
    H*X^b₁ ≤ T^(1-b₁)*M^b₁*R^(δ*b₁) := by
  have hm := hh.trans_le ht
  have h₁ := Real.rpow_le_rpow hh.le ht (sub_pos.mpr hb.2).le
  have h₂ := Real.rpow_le_rpow (mul_pos hh hx).le h hb.1.le
  refine le_trans (le_of_eq ?_) ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_)
  · rw [Real.mul_rpow hh.le hx.le,← mul_assoc,← Real.rpow_add hh,
      sub_add_cancel,Real.rpow_one]
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),mul_assoc]

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
