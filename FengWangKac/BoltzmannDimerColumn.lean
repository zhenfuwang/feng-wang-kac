import FengWangKac.BoltzmannDimerGeometry

/-! # Column square estimates from comparability at the finest grid scale -/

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

def columnSquare (D : Dimer N) (μ : Measure Velocity) (y : Velocity) :=
  ∫ x, D.kernel (x,y) * D.kernel (x,y) ∂μ

theorem columnSquare_nonneg (D : Dimer N) (μ : Measure Velocity) (y : Velocity) :
    0 ≤ D.columnSquare μ y := integral_nonneg fun _ => mul_self_nonneg _

theorem first_cycle (D : Dimer N) (μ : Measure Velocity) [IsProbabilityMeasure μ] :
    D.cycle μ 0 = ∫ y, D.columnSquare μ y ∂μ := D.cycle_square μ 0

theorem columnSquare_test (D : Dimer N) (μ : Measure Velocity) [IsProbabilityMeasure μ] :
    Test (D.columnSquare μ) :=
  ((D.kernel_test.mul D.kernel_test).comp measurable_swap).int μ

variable [IsProbabilityMeasure μ]

theorem RowBound.square_le (h : D.RowBound μ) (hb : 0 ≤ B)
    (hu : ∀ x, D.kernel (x,y) ≤ B) : D.columnSquare μ y ≤ B := by
  have ht := D.chain_column μ 0 y
  have he : D.columnSquare μ y ≤ ∫ x, B * D.kernel (x,y) ∂μ :=
    integral_mono ((ht.mul ht).integ μ) ((ht.integ μ).const_mul _)
      (fun x => mul_le_mul_of_nonneg_right (hu x) (D.nonneg _))
  rw [integral_const_mul,D.column_eq μ] at he
  exact he.trans (mul_le_of_le_one_right hb (h.row_le _))

abbrev compartment (R L : ℝ) (b : Mesh R (scale L 0)) :=
  {y | ‖y‖ ≤ R ∧ grid R (scale L 0) y = b}

theorem compartment_meas (R L : ℝ) (b : Mesh R (scale L 0)) :
    MeasurableSet (compartment R L b) :=
  (measurableSet_le measurable_norm measurable_const).inter (grid_meas R _ b)

namespace Geometry

variable (hg : D.Geometry R L)
include hg

theorem column_cap (h : D.RowBound μ) (b : Mesh R (scale L 0))
    (hb : 0 < μ.real (compartment R L b)) (hy : y ∈ compartment R L b) :
    D.columnSquare μ y ≤ exp (1/2) / μ.real (compartment R L b) := by
  apply h.square_le (by positivity)
  intro v
  let J := compartment R L b
  have hv : ∀ z ∈ J, exp (-(1/2)) * D.kernel (v,y) ≤ D.kernel (v,z) := by
    intro z hz
    simpa [level] using hg.local_ratio 0 v hy.1 hz.1 (hy.2.trans hz.2.symm)
  have ht := (D.row_test v).integ μ
  have he := (setIntegral_mono_on (integrable_const _) ht.integrableOn
    (compartment_meas R L b) hv).trans
    (setIntegral_le_integral ht (ae_of_all _ (fun _ => D.nonneg _)))
  rw [setIntegral_const,smul_eq_mul,← D.row_eq μ,exp_neg] at he
  have he' := he.trans (h.row_le v)
  rw [le_div_iff₀ hb]
  field_simp at he'
  linarith only [he']

theorem column_integral (h : D.RowBound μ) (b : Mesh R (scale L 0)) :
    (∫ y in compartment R L b, D.columnSquare μ y ∂μ) ≤ exp (1/2) := by
  rcases (measureReal_nonneg (μ := μ) (s := compartment R L b)).eq_or_lt with hz|hb
  · have he := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz.symm
    rw [Measure.restrict_eq_zero.mpr he,integral_zero_measure]
    exact (exp_pos _).le
  refine (setIntegral_mono_on ((D.columnSquare_test μ).integ μ).integrableOn
    (integrable_const _) (compartment_meas R L b) (fun _ hy => hg.column_cap h b hb hy)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_div_cancel₀ _ hb.ne']

end Geometry

end Dimer

end Matching

end FengWangKac.Boltzmann
