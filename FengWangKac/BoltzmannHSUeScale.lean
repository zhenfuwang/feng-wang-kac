import FengWangKac.BoltzmannHSUeCollision

/-! # A fixed gain in the Hölder exponent independent of derivative order -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

def gain (ν₀ : ℝ) := ν₀/8

theorem gain_range (hν : ν₀ ∈ Ioo (0:ℝ) 2) : gain ν₀ ∈ Ioo (0:ℝ) (1/4) := by
  unfold gain
  constructor <;> linarith [hν.1,hν.2]

theorem gain_identity (hh : 0 < h) (d : ℕ) (α ν₀ : ℝ) :
    h^(-(3/4)*ν₀) * h^(order (d+2) α) * h^(gain ν₀) * h^(gain ν₀) =
      h^(target d α ν₀) := by
  rw [← Real.rpow_add hh,← Real.rpow_add hh,← Real.rpow_add hh]
  congr 1
  unfold target gain
  ring

theorem radial_tail (v : Velocity) : radius v^4*tail 8 v ≤ 81 := by
  have hR := radius_pos v
  have h₀ := bracket_ge_one v
  have h₁ : ‖v‖ ≤ bracket v := by nlinarith only [h₀,bracket_sq v]
  have hr : radius v ≤ 3*bracket v := by unfold radius; linarith
  rw [tail,← div_eq_mul_inv,div_le_iff₀ (pow_pos (bracket_pos _) _)]
  refine (pow_le_pow_left₀ hR.le hr 4).trans ?_
  rw [mul_pow]
  norm_num
  exact pow_le_pow_right₀ h₀ (by decide : 4 ≤ 8)

def coefficient (ν₀ l c A : ℝ) :=
  (l*2^(-1-ν₀))*compactFloor c A*(Third.mass/2)

theorem coefficient_pos (hl : 0 < l) (hc : 0 < c) (ν₀ A : ℝ) : 0 < coefficient ν₀ l c A := by
  have hi := compactFloor_pos hc A
  have ht := Third.mass_pos
  unfold coefficient
  positivity

structure Barrier (b : Angular) (d : ℕ) (M ν₀ l γ T c A B : ℝ) : Prop where
  positive : 0 < B
  tail : T*budget 8 (d+2) M ≤ B
  average : 8192*T*budget 8 (d+2) M*polynomialMass ≤ Third.mass/2*B
  strict : sweep*81*(2*budget 8 (d+2) M + T*expense b d M ν₀ γ) < coefficient ν₀ l c A*B

theorem barrier (hb : PowerAngles b β ν₀ (π/2) l D) (hc : 0 < c)
    (d : ℕ) (M γ T A : ℝ) : ∃ B, Barrier b d M ν₀ l γ T c A B := by
  have ht := coefficient_pos hb.lower_pos hc ν₀ A
  have hm := half_pos Third.mass_pos
  obtain ⟨B,hB⟩ := exists_gt (max (max (0:ℝ) (T*budget 8 (d+2) M))
    (max ((8192*T*budget 8 (d+2) M*polynomialMass)/(Third.mass/2))
      ((sweep*81*(2*budget 8 (d+2) M + T*expense b d M ν₀ γ))/coefficient ν₀ l c A)))
  rcases max_lt_iff.mp hB with ⟨h₀,h₁⟩
  obtain ⟨hi,hj⟩ := max_lt_iff.mp h₀
  obtain ⟨hu,hv⟩ := max_lt_iff.mp h₁
  rw [div_lt_iff₀ hm,mul_comm B] at hu
  rw [div_lt_iff₀ ht,mul_comm B] at hv
  exact ⟨B,hi,hj.le,hu.le,hv⟩

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
