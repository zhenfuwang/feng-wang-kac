import FengWangKac.BoltzmannDimerHarmonic

/-! # A measurable cubical partition at arbitrary positive scale -/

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

def divisions (R a : ℝ) := ⌊2*R*a⌋₊ + 1

abbrev Mesh (R a : ℝ) := Fin 3 → Fin (divisions R a)

def grid (R a : ℝ) (v : Velocity) : Mesh R a := fun i =>
  ⟨min ⌊(v i+R)*a⌋₊ ⌊2*R*a⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem grid_meas (R a : ℝ) (b : Mesh R a) : MeasurableSet {x | grid R a x = b} := by
  have hh : {x | grid R a x = b} =
      ⋂ i : Fin 3, {x : Velocity | min ⌊(x i+R)*a⌋₊ ⌊2*R*a⌋₊ = (b i).val} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter,funext_iff,Fin.ext_iff,grid]
  rw [hh]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable (fun x : Velocity => x i) := by fun_prop
  have hu : Measurable (fun x : Velocity => min ⌊(x i+R)*a⌋₊ ⌊2*R*a⌋₊) :=
    (((hm.add_const R).mul_const a).nat_floor).min measurable_const
  exact hu (measurableSet_singleton (b i).val)

theorem grid_val (ha : 0 ≤ a) (hx : ‖x‖ ≤ R) (i : Fin 3) :
    (grid R a x i).val = ⌊(x i+R)*a⌋₊ := by
  have hb : x i ≤ R := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le x i).trans hx))
  exact min_eq_left (Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) ha))

theorem grid_coord (ha : 0 < a) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (he : grid R a x = grid R a y) (i : Fin 3) :
    (x i - y i) * a ≤ 1 := by
  have he' := congrArg Fin.val (congrFun he i)
  rw [grid_val ha.le hx,grid_val ha.le hy] at he'
  have hl : |y i| ≤ R := (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le y i).trans hy)
  have hu := Nat.lt_floor_add_one ((x i+R)*a)
  rw [he'] at hu
  have hb := Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp hl).1] : 0 ≤ y i+R) ha.le)
  linarith only [hu,hb]

theorem grid_diameter (ha : 0 < a) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (he : grid R a x = grid R a y) : ‖x-y‖ * a ≤ 2 := by
  have hh (i : Fin 3) : ‖(x-y) i‖ ^ 2 * a ^ 2 ≤ 1 := by
    have hb : |(x i-y i)*a| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [grid_coord ha hy hx he.symm i],grid_coord ha hx hy he i⟩
    rw [← mul_pow,Real.norm_eq_abs,PiLp.sub_apply,← abs_of_pos ha,← abs_mul]
    exact pow_le_one₀ (abs_nonneg _) hb
  have hu : (‖x-y‖ * a)^2 ≤ 3 := by
    rw [mul_pow,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
    simpa using (sum_le_sum (s := Finset.univ) (fun i _ => hh i))
  nlinarith

end Dimer

end Matching

end FengWangKac.Boltzmann
