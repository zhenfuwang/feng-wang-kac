import FengWangKac.BoltzmannDimerSeries

/-! # Differentiation exposes the diagonal of the two-root moment -/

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

theorem weight_deriv (N j : ℕ) (s : ℝ) :
    HasDerivAt (fun t => weight N t (j+1)) (N * weight N s j) s := by
  have he := ((((hasDerivAt_id' s).const_mul (N:ℝ)).pow (j+1)).div_const
    (↑(j+1).factorial : ℝ))
  unfold weight
  convert he using 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  field_simp

theorem egf_deriv (N m : ℕ) (a : ℕ → ℝ) (s : ℝ) :
    HasDerivAt (fun t => egf N t (m+1) a) (N * egf N s m (fun j => a (j+1))) s := by
  have he : (fun t => egf N t (m+1) a) = fun t =>
      (∑ j ∈ range (m+1), weight N t (j+1)*a (j+1)) + a 0 := by
    funext t
    rw [egf,sum_range_succ',weight_zero,one_mul]
  rw [he,egf,Finset.mul_sum]
  apply HasDerivAt.add_const
  refine HasDerivAt.fun_sum fun j _ => ?_
  rw [← mul_assoc]
  exact (weight_deriv N j s).mul_const _

variable (D) (μ)

def seriesA (s : ℝ) (m : ℕ) := egf N s m (D.mA μ)
def seriesB (s : ℝ) (m : ℕ) (x : Velocity) := egf N s m (fun j => D.mB μ j x)
def seriesC (s : ℝ) (m : ℕ) (x y : Velocity) := egf N s m (fun j => D.mC μ j x y)
def seriesD (s : ℝ) (m : ℕ) (x y : Velocity) := egf N s m (fun j => D.mD μ j x y)

theorem seriesA_step (hs : 0 ≤ s) (m : ℕ) : D.seriesA μ s m ≤ D.seriesA μ s (m+1) :=
  egf_le_succ _ hs (D.mA_nonneg μ) m

variable [IsProbabilityMeasure μ]

theorem seriesA_init (m : ℕ) : D.seriesA μ 0 m = 1 := by rw [seriesA,egf_at_zero,D.mA_zero μ]
theorem seriesA_base (s : ℝ) : D.seriesA μ s 0 = 1 := by rw [seriesA,egf_zero,D.mA_zero μ]

theorem seriesA_pos (hs : 0 ≤ s) (m : ℕ) : 0 < D.seriesA μ s m := by
  induction m with
  | zero => rw [D.seriesA_base μ]; exact one_pos
  | succ m ih => exact ih.trans_le (D.seriesA_step μ hs m)

theorem seriesB_test (s : ℝ) (m : ℕ) : Test (D.seriesB μ s m) :=
  egf_test _ _ _ (D.mB_test μ)

theorem seriesC_test (s : ℝ) (m : ℕ) :
    Test (fun p : Pair => D.seriesC μ s m p.1 p.2) :=
  egf_test _ _ _ (D.mC_test μ)

theorem seriesD_test (s : ℝ) (m : ℕ) :
    Test (fun p : Pair => D.seriesD μ s m p.1 p.2) :=
  egf_test _ _ _ (D.mD_test μ)

theorem seriesA_deriv (m : ℕ) (s : ℝ) :
    HasDerivAt (fun t => D.seriesA μ t (m+1))
      (N * ∫ x, D.seriesC μ s m x x ∂μ) s := by
  have h := egf_deriv N m (D.mA μ) s
  simp_rw [D.mA_step μ] at h
  rw [egf_integral N s m μ (F := fun j z => D.mC μ j z z) (fun j =>
    (D.mC_test μ j).comp (measurable_id.prodMk measurable_id))] at h
  exact h

end Dimer

end Matching

end FengWangKac.Boltzmann
