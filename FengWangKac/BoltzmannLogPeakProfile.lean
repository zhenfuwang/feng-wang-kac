import FengWangKac.BoltzmannLogPeakGeometry

/-! # Dyadic profiles with a critical power envelope -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LogPeak
open RightPeak MassTime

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

def increasing (A : ℝ) := (2:ℝ)^A

def decreasing (A b₁ : ℝ) := (2:ℝ)^(A-b₁)

theorem increasing_gt (ha : 0 < A) : 1 < increasing A :=
  Real.one_lt_rpow (by norm_num) ha

theorem decreasing_mem (hb : A < b₁) : decreasing A b₁ ∈ Ico (0:ℝ) 1 :=
  ⟨by unfold decreasing; positivity,Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (sub_neg.mpr hb)⟩

theorem radius_pow (n : ℕ) (A : ℝ) : (MassTime.radius n)^A = ((2:ℝ)^(-A))^n := by
  rw [MassTime.radius,one_div,Real.rpow_neg (by norm_num),← Real.inv_rpow (by norm_num),
    ← Real.rpow_natCast,← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),mul_comm]

theorem radius_dec (n : ℕ) (A b₁ : ℝ) :
    (MassTime.radius n)^(b₁-A) = (decreasing A b₁)^n := by
  rw [radius_pow,neg_sub,decreasing]

theorem radius_inc (n : ℕ) (A : ℝ) :
    ((MassTime.radius n)^A)⁻¹ = (increasing A)^n := by
  rw [radius_pow,Real.rpow_neg (by norm_num),inv_pow,inv_inv,increasing]

theorem profile_le (ha : 0 < A) (hb : A < b₁) (hz : 0 < Z) (n : ℕ) :
    profile (increasing A) (decreasing A b₁) (Z^b₁) n ≤ Z^A := by
  have hr := radius_pos n
  rw [profile,← radius_dec,← radius_inc]
  rcases le_total 1 (Z*MassTime.radius n) with h|h
  · apply min_le_of_left_le
    rw [← one_div,div_le_iff₀ (by positivity),← Real.mul_rpow hz.le hr.le]
    exact Real.one_le_rpow h ha.le
  apply min_le_of_right_le
  have he := Real.rpow_le_one (mul_pos hz hr).le h (sub_pos.mpr hb).le
  rw [Real.mul_rpow hz.le hr.le,Real.rpow_sub hz,div_mul_eq_mul_div,
    div_le_one (by positivity)] at he
  exact he

end LogPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
