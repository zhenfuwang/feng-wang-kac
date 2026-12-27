import FengWangKac.BoltzmannStaticProduction
import FengWangKac.BoltzmannBudgetLimit

/-! # Particle numbers and rare marks along the packet scales -/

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

def size (R : ℝ) := ⌈exp (16*R^2)⌉₊

theorem size_lower (R : ℝ) : exp (16*R^2) ≤ (size R:ℝ) := Nat.le_ceil _

theorem size_upper (R : ℝ) : (size R:ℝ) ≤ 2*exp (16*R^2) := by
  unfold size
  linarith [Nat.ceil_lt_add_one (exp_pos (16*R^2)).le,
    Real.one_le_exp_iff.mpr (show 0 ≤ 16*R^2 by positivity)]

theorem size_pos (R : ℝ) : 0 < size R := by
  exact_mod_cast (exp_pos _).trans_le (size_lower R)

theorem size_two (hr : 1 ≤ R) : 2 ≤ size R := by
  have h : (2:ℝ) ≤ size R :=
    le_trans (by nlinarith [Real.add_one_le_exp (16*R^2)]) (size_lower R)
  exact_mod_cast h

theorem inverse_size (R : ℝ) : (size R:ℝ)⁻¹ ≤ exp (-16*R^2) := by
  rw [neg_mul,Real.exp_neg]
  exact inv_anti₀ (exp_pos _) (size_lower R)

theorem size_error (hd : d ≤ tiny R) : error (size R) d ≤ 3*exp (-16*R^2) := by
  have ht := (tail_exp_inv (size_pos R)).trans (inverse_size R)
  have hx := (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (size R))).trans
    (mul_le_mul_of_nonneg_right (size_upper R) (show 0 ≤ tiny R from (exp_pos _).le))
  have h : 2*exp (16*R^2)*tiny R ≤ 2*exp (-16*R^2) := by
    rw [tiny,mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [sq_nonneg R])) (by norm_num)
  unfold error
  linarith only [ht,hx,h]

theorem size_top : Tendsto size atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n:ℝ),eventually_ge_atTop (1:ℝ)] with R hn hr
  have h : (n:ℝ) ≤ size R :=
    le_trans (by nlinarith [Real.add_one_le_exp (16*R^2)]) (size_lower R)
  exact_mod_cast h

theorem size_growth (hγ : VerySoft γ) (hc : 0 < c) :
    Tendsto (fun R => (size R:ℝ) * (c * intensity γ R)) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [negligible hγ 0 |B| (by norm_num : (2:ℝ) < 16) hc] with R h
  simp only [pow_zero,mul_one] at h
  have hp : 0 < (size R:ℝ) := by exact_mod_cast size_pos R
  refine (le_abs_self B).trans ?_
  rw [← div_le_iff₀' hp,div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (inverse_size R) (abs_nonneg _)).trans h

end Packets.Static

end FengWangKac.Boltzmann
