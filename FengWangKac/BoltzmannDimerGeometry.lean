import FengWangKac.BoltzmannDimerGrid

/-! # Applying the cell estimates under local comparability and small outer rows -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}
variable {ι : Type*} [Fintype ι] {J₀ : Set Velocity} {δ₀ : ℝ}

structure Geometry (D : Dimer N) (R L : ℝ) : Prop where
  radius : 0 < R
  slope : 0 < L
  outside : ∀ v x, R < ‖x‖ → D.kernel (v,x) ≤ 1/2
  compare : ∀ v x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
    D.kernel (v,x) ≤ exp (L * ‖x-y‖) * D.kernel (v,y)

def scale (L : ℝ) (j : ℕ) := 4*L / level j

def gridCost (R L : ℝ) := 8 * (8*R*L)^3

theorem gridCost_nonneg (hR : 0 ≤ R) (hL : 0 ≤ L) : 0 ≤ gridCost R L := by
  unfold gridCost
  positivity

theorem mesh_card (hR : 0 ≤ R) (hL : 0 ≤ L) (j : ℕ) :
    (Fintype.card (Mesh R (scale L j)) : ℝ) ≤ 8 + gridCost R L / level j ^ 2 := by
  have hs := level_pos j
  have ha : 0 ≤ scale L j := by unfold scale; positivity
  simp only [Mesh,Fintype.card_fun,Fintype.card_fin,divisions,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one]
  have he := Nat.floor_le (show 0 ≤ 2*R*scale L j by positivity)
  refine (pow_le_pow_left₀ (by positivity) (add_le_add he (le_refl (1:ℝ))) 3).trans ?_
  rw [show 2*R*scale L j = 8*R*L / level j by unfold scale; ring]
  rcases le_total (8*R*L / level j) 1 with h|h
  · refine (pow_le_pow_left₀ (by positivity) (add_le_add h (le_refl (1:ℝ))) 3).trans ?_
    norm_num
    exact div_nonneg (gridCost_nonneg hR hL) (sq_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl _) h) 3).trans ?_
  rw [← two_mul,mul_pow,div_pow,← mul_div_assoc,show (2:ℝ)^3 = 8 by norm_num]
  exact le_add_of_nonneg_of_le (by norm_num)
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (level_ge j) (by decide : 2 ≤ 3)))

namespace Geometry

variable [IsProbabilityMeasure μ] (hg : D.Geometry R L)

include hg

theorem inside {x : Velocity} (hx : 1/2 < D.row μ x) : ‖x‖ ≤ R := by
  by_contra! ho
  have ht : Test (fun v => D.kernel (v,x)) :=
    D.kernel_test.comp (measurable_id.prodMk measurable_const)
  have hh := integral_mono (ht.integ μ) (integrable_const (1/2 : ℝ))
    (fun v => hg.outside v x ho)
  rw [D.column_eq μ,integral_const] at hh
  exact hx.not_ge (by simpa using hh)

omit [IsProbabilityMeasure μ] in
theorem local_ratio (j : ℕ) (v : Velocity) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (he : grid R (scale L j) x = grid R (scale L j) y) :
    exp (-(level j/2)) * D.kernel (v,x) ≤ D.kernel (v,y) := by
  have hp := level_pos j
  have hl := hg.slope
  have hd := grid_diameter (show 0 < scale L j by unfold scale; positivity) hx hy he
  rw [scale,← mul_div_assoc,div_le_iff₀ hp] at hd
  refine (mul_le_mul_of_nonneg_left (hg.compare v x y hx hy) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← exp_add]
  exact mul_le_of_le_one_left (D.nonneg _) (exp_le_one_iff.mpr (by linarith only [hd]))

def cells (hg : D.Geometry R L) (μ : Measure Velocity) [IsProbabilityMeasure μ] (j : ℕ) :
    D.Cells μ (exp (-(level j/2))) (Mesh R (scale L j)) where
  label := grid R (scale L j)
  meas := grid_meas _ _
  compare v _ _ hx hy he := hg.local_ratio j v (hg.inside hx) (hg.inside hy) he

theorem trace_bound (h : D.RowBound μ) (n : ℕ) :
    D.penalty μ n ≤ 8 * log ((n:ℝ)+1) +
      2*(16 * exp 1 * D.cycle μ 0 + gridCost R L) := by
  have hc := gridCost_nonneg hg.radius.le hg.slope.le
  have h₀ := D.cycle_nonneg μ 0
  refine penalty_bound (by norm_num) (by positivity) (fun j => ?_) n
  refine ((hg.cells μ j).cycle_bound j h).trans ?_
  refine (add_le_add (le_refl _) (mesh_card hg.radius.le hg.slope.le j)).trans_eq ?_
  ring

end Geometry

end Dimer

end Matching

end FengWangKac.Boltzmann
