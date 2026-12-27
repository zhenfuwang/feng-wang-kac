import FengWangKac.BoltzmannStaticScale

/-! # Absorption of both errors at the packet scale, uniformly in the chosen rate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

def strength (b : Angular) (γ α : ℝ) := α^2 * creation b γ * log 2 / 8

theorem strength_pos (hb : PowerAngles b β ν₀ (π/2) l D) (γ : ℝ) (hα : 0 < α) :
    0 < strength b γ α := by
  have hp := creation_pos hb γ
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold strength
  positivity

theorem main_term (hb : PowerAngles b β ν₀ (π/2) l D) (hr : 0 < R)
    (hα : 0 < α) (hd : AtScale μ R α M) (γ : ℝ) :
    4*strength b γ α * intensity γ R ≤
      μ.real (first R) * μ.real (second R) * (creation b γ * R^γ * log 2)/2 := by
  have hp := creation_pos hb γ
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hm := packetMass_pos R
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hd.right hd.left (mul_pos hα hm).le measureReal_nonneg)
      (show 0 ≤ creation b γ * R^γ * log 2 by positivity)) (show (0:ℝ) ≤ 2 by norm_num))
  unfold strength intensity
  ring

theorem cost_small (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hα : 0 < α) (hL : 0 ≤ L) :
    ∀ᶠ R in atTop, ∀ d ∈ Icc 0 (tiny R),
      error (size R) d * penalty (creation b γ * R^γ) L ≤
        2*strength b γ α * intensity γ R := by
  have hp := creation_pos hb γ
  have hs := strength_pos hb γ hα
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    negligible hγ 0 (3*penalty (creation b γ) L) (by norm_num : (2:ℝ) < 16)
      (mul_pos (by norm_num : (0:ℝ) < 2) hs)] with R hr h d hd
  have hr' := zero_lt_one.trans_le hr
  have hu := mul_le_of_le_one_right hp.le (Real.rpow_le_one_of_one_le_of_nonpos hr hγ.nonpos)
  have hq : penalty (creation b γ * R^γ) L ≤ penalty (creation b γ) L := by
    unfold penalty
    exact add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add hu le_rfl) hl.le) (by norm_num)) le_rfl
  refine (mul_le_mul_of_nonneg_left hq (error_nonneg _ hd.1)).trans ?_
  refine (mul_le_mul_of_nonneg_right (size_error hd.2) (penalty_nonneg hp.le hL)).trans ?_
  simp only [pow_zero,mul_one] at h
  rwa [mul_right_comm]

end Packets.Static

end FengWangKac.Boltzmann
