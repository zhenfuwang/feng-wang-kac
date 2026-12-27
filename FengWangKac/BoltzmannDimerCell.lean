import FengWangKac.BoltzmannDimerRows

/-! # A lower bound for the variance on one measurable cell -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}
variable {ι : Type*} {J₀ : Set Velocity} {δ₀ : ℝ}

variable [IsProbabilityMeasure μ]

def defect (μ : Measure Velocity) (J : Set Velocity) (f : Velocity → ℝ) :=
  (∫ y in J, f y ^ 2 ∂μ) - (μ.real J)⁻¹ * ∫ y in J, f y ∂μ

theorem defect_empty (μ : Measure Velocity) (f : Velocity → ℝ) :
    defect μ ∅ f = 0 := by simp [defect]

theorem defect_le (hf : Test f) (hp : ∀ y, 0 ≤ f y) (hi : (∫ y, f y ∂μ) ≤ 1)
    (J : Set Velocity) (c : ℝ) : defect μ J f ≤ ∫ y in J, (f y-c)^2 ∂μ := by
  by_cases hz : μ.real J = 0
  · have he : μ J = 0 := (measureReal_eq_zero_iff (measure_ne_top μ J)).mp hz
    simp [defect,Measure.restrict_eq_zero.mpr he]
  have hm : 0 < μ.real J := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  have h₀ : 0 ≤ ∫ y in J, f y ∂μ := integral_nonneg hp
  have h₁ := (setIntegral_le_integral (s := J) (hf.integ μ) (ae_of_all _ hp)).trans hi
  have he : (fun y => (f y - c)^2) = fun y => f y ^ 2 - (2*c)*f y + c^2 := by
    funext y
    ring
  have ht := ((hf.pow 2).integ μ).integrableOn (s := J)
  have hu := ((hf.integ μ).integrableOn (s := J)).const_mul (2*c)
  rw [he,integral_add (show Integrable (fun z => (f z)^2 - 2*c*f z) (μ.restrict J) from ht.sub hu) (integrable_const _),integral_sub ht hu,integral_const_mul,
    setIntegral_const,smul_eq_mul,defect]
  field_simp
  nlinarith only [sq_nonneg (μ.real J * c - ∫ y in J, f y ∂μ),
    mul_le_of_le_one_left h₀ h₁]

/-- Only rows above one half need a local comparison. -/
structure Cells (D : Dimer N) (μ : Measure Velocity) (δ : ℝ) (ι : Type*) where
  label : Velocity → ι
  meas : ∀ i, MeasurableSet {x | label x = i}
  compare : ∀ v x y, 1/2 < D.row μ x → 1/2 < D.row μ y → label x = label y →
    δ * D.kernel (v,x) ≤ D.kernel (v,y)

namespace Cells

variable (P : D.Cells μ δ ι)

def cell (i : ι) := {x | 1/2 < D.row μ x ∧ P.label x = i}

theorem cell_meas (i : ι) : MeasurableSet (P.cell i) :=
  (measurableSet_lt measurable_const (D.row_test' μ).meas).inter (P.meas i)

theorem minorant (hd : 0 ≤ δ) (hf : Test f) (hp : ∀ y, 0 ≤ f y)
    (hi : (∫ y, f y ∂μ) ≤ 1) (i : ι) :
    ∃ L : Velocity → ℝ, Test L ∧ δ/2 * defect μ (P.cell i) f ≤ (∫ x, L x ∂μ) ∧
      ∀ x c, L x ≤ ∫ y in P.cell i, D.kernel (x,y) * (f y-c)^2 ∂μ := by
  by_cases he : 0 < defect μ (P.cell i) f
  · have hn : (P.cell i).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,defect_empty] at he
      exact lt_irrefl _ he
    obtain ⟨w,hw,hl⟩ := hn
    let a := defect μ (P.cell i) f
    have ht : Test (fun x => D.kernel (x,w)) :=
      D.kernel_test.comp (measurable_id.prodMk measurable_const)
    refine ⟨fun x => δ * D.kernel (x,w) * a,((Test.const _).mul ht).mul (Test.const _),?_,?_⟩
    · rw [integral_mul_const,integral_const_mul,D.column_eq μ]
      exact mul_le_mul_of_nonneg_right ((div_eq_mul_inv δ 2).trans_le
        (mul_le_mul_of_nonneg_left (by simpa using hw.le : (2:ℝ)⁻¹ ≤ D.row μ w) hd)) he.le
    intro x c
    have ht' := (hf.sub (Test.const c)).pow 2
    refine (mul_le_mul_of_nonneg_left (defect_le hf hp hi (P.cell i) c)
      (mul_nonneg hd (D.nonneg (x,w)))).trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((ht'.integ μ).const_mul _).integrableOn
      (((D.row_test x).mul ht').integ μ).integrableOn (P.cell_meas i) fun y hy =>
        mul_le_mul_of_nonneg_right (P.compare x w y hw hy.1 (hl.trans hy.2.symm)) (sq_nonneg _)
  refine ⟨fun _ => 0,Test.const 0,?_,fun x c => integral_nonneg fun y =>
    mul_nonneg (D.nonneg _) (sq_nonneg _)⟩
  rw [integral_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt he)

end Cells

end Dimer

end Matching

end FengWangKac.Boltzmann
