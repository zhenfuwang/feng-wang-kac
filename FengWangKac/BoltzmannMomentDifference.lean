import FengWangKac.BoltzmannShortLog

/-! # A power difference bound exploiting conservation of the two incoming energies -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

theorem lower_power_tangent {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 0 ≤ p) :
    x ^ (1+p) - y ^ (1+p) ≤ (1+p)*x^p*(x-y) := by
  have hs : -1 ≤ y/x-1 := by linarith only [div_pos hy hx]
  have hu := one_add_mul_self_le_rpow_one_add hs
    (le_add_of_nonneg_right hp : 1 ≤ 1+p)
  rw [add_sub_cancel,Real.div_rpow hy.le hx.le] at hu
  have he := (le_div_iff₀ (Real.rpow_pos_of_pos hx (1+p))).mp hu
  rw [Real.rpow_add hx,Real.rpow_one] at he ⊢
  field_simp at he
  apply (mul_le_mul_iff_right₀ hx).mp
  linarith only [he,mul_le_mul_of_nonneg_left he hx.le]

theorem power_chord {x y p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : p ∈ Icc 0 1) (he : y ≤ x) :
    (x^p - y^p) * x ≤ x^p * (x-y) := by
  have hh := Real.rpow_le_rpow_of_nonpos hy he (sub_nonpos.mpr hp.2)
  rw [Real.rpow_sub_one hx.ne',Real.rpow_sub_one hy.ne'] at hh
  linarith only [(div_le_div_iff₀ hx hy).mp hh]

theorem energy_power_chord {x y p R : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : p ∈ Icc 0 1) (h₁ : x ≤ R) (h₂ : y ≤ R) (hR : R ≤ x+y) :
    |x^p-y^p| * R ≤ 2*R^p*|x-y| := by
  have hu (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (he : y ≤ x)
      (hr : x ≤ R) (hs : R ≤ x+y) :
      |x^p-y^p| * R ≤ 2*R^p*|x-y| := by
    have hc := Real.rpow_le_rpow hy.le he hp.1
    rw [abs_of_nonneg (sub_nonneg.mpr hc),abs_of_nonneg (sub_nonneg.mpr he)]
    linarith only [power_chord hx hy hp he,
      mul_le_mul_of_nonneg_left (show R ≤ 2*x by linarith only [hs,he]) (sub_nonneg.mpr hc),
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hr hp.1) (sub_nonneg.mpr he)]
  rcases le_total y x with h|h
  · exact hu x y hx hy h h₁ hR
  rw [abs_sub_comm,abs_sub_comm x y]
  exact hu y x hy hx h h₂ (by rwa [add_comm])

theorem linearEnergy_gap {x y : Velocity} (hx : linearEnergy x ≤ R)
    (hy : linearEnergy y ≤ R) :
    |linearEnergy x - linearEnergy y| ≤ 2*√R*‖x-y‖ := by
  have h (v : Velocity) (hv : linearEnergy v ≤ R) : ‖v‖ ≤ √R :=
    Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_left zero_le_one) hv)
  rw [linearEnergy,linearEnergy,add_sub_add_left_eq_sub,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith only [h x hx,h y hy]) (abs_norm_sub_norm_le _ _)
    (abs_nonneg _) (by positivity)

end FengWangKac.Boltzmann
