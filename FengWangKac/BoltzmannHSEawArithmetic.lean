import FengWangKac.BoltzmannHSEavChoice

/-! # Reserve and induction constants in the positive recurrence -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

theorem reserve_power (hB : 1 ≤ B) (hr : 0 < r) (hu : r ≤ 1)
    (hα : α ≤ 3) (hM : B ≤ M) :
    B*r^2*(√r)^3 ≤ M*r^α := by
  have hh : (√r)^3 ≤ r := by
    have h : √r ≤ 1 := Real.sqrt_le_one.mpr hu
    calc
      (√r)^3 = r*√r := by rw [pow_succ,Real.sq_sqrt hr.le]
      _ ≤ r := mul_le_of_le_one_right hr.le h
  calc
    B*r^2*(√r)^3 ≤ B*r^2*r := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = B*r^(3:ℝ) := by norm_num; ring
    _ ≤ M*r^α := mul_le_mul hM
      (Real.rpow_le_rpow_of_exponent_ge hr hu hα) (by positivity) (by linarith)

theorem reserve_power' (hB : 1 ≤ B) (hr : 0 < r) (hu : r ≤ 1)
    (hα : α ∈ Ioc (0:ℝ) 3) (hM : B ≤ M) (hR : r ≤ R) :
    B*r^2*(√r)^3 ≤ M*R^α :=
  (reserve_power hB hr hu hα.2 hM).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr.le hR hα.1.le) (by linarith))

theorem base_power (hR : 0 < R) (hr : R ≤ r) (hα : 0 < α)
    (hM : (R^α)⁻¹ ≤ M) : 1 ≤ M*r^α := by
  calc
    1 = (R^α)⁻¹ * R^α := (inv_mul_cancel₀ (by positivity)).symm
    _ ≤ M*r^α := mul_le_mul hM (Real.rpow_le_rpow hR.le hr hα.le) (by positivity)
      (le_trans (by positivity) hM)

theorem power_step (hR : 0 < R) (hr : 0 < r) (hu : r ≤ 1)
    (hα : α ≤ 3+ν₀) (hM : 0 ≤ M)
    (hC : C * R^α ≤ 3/4) (hD : 4*D ≤ M) :
    C*(M*(R*r)^α) + D*r^(3+ν₀) ≤ M*r^α := by
  have hh := mul_le_mul_of_nonneg_right hC (show 0 ≤ M*r^α by positivity)
  have hd := mul_le_mul_of_nonneg_right hD (show 0 ≤ r^(3+ν₀) by positivity)
  have he := Real.rpow_le_rpow_of_exponent_ge hr hu hα
  rw [Real.mul_rpow hR.le hr.le]
  linarith only [hh,hd,mul_le_mul_of_nonneg_left he hM]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
