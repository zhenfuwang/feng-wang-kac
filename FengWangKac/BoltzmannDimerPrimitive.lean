import FengWangKac.BoltzmannDimerLogDerivative

/-! # Integration of the finite trace inequality up to parameter one -/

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

variable (D) (μ)

def paths (m : ℕ) (s : ℝ) :=
  ∑ j ∈ range (2*m+1), s^(j+1) * D.pathMass μ j

def cycles (m : ℕ) (s : ℝ) :=
  ∑ j ∈ range m, s^(2*j+1+1) * (D.cycle μ j / (2*(j:ℝ)+2))

def penalty (m : ℕ) := ∑ j ∈ range m, D.cycle μ j / (2*(j:ℝ)+2)

theorem paths_deriv (m : ℕ) (s : ℝ) :
    HasDerivAt (D.paths μ m) (D.pathRate μ m s) s := by
  unfold paths pathRate
  refine HasDerivAt.fun_sum fun j _ => ?_
  convert (hasDerivAt_pow (j+1) s).mul_const (D.pathMass μ j) using 1
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_assoc]

theorem cycles_deriv (m : ℕ) (s : ℝ) :
    HasDerivAt (D.cycles μ m) (D.cycleRate μ m s) s := by
  unfold cycles cycleRate
  refine HasDerivAt.fun_sum fun j _ => ?_
  convert (hasDerivAt_pow (2*j+1+1) s).mul_const (D.cycle μ j / (2*(j:ℝ)+2)) using 1
  rw [Nat.add_sub_cancel,show (↑(2*j+1+1 : ℕ) : ℝ) = 2*(j:ℝ)+2 by push_cast; ring]
  field_simp

variable [IsProbabilityMeasure μ]

theorem seriesA_log (hN : 0 < N) (m : ℕ) :
    log (D.seriesA μ 1 (m+1)) ≤ N * D.paths μ m 1 + D.penalty μ m := by
  let f := fun t => log (D.seriesA μ t (m+1)) - (N * D.paths μ m t + D.cycles μ m t)
  have hd (t : ℝ) (ht : 0 ≤ t) : ∃ r, HasDerivAt f r t ∧ r ≤ 0 := by
    have hp := (D.seriesA_deriv μ m t).log (D.seriesA_pos μ ht _).ne'
    have hq := ((D.paths_deriv μ m t).const_mul (N:ℝ)).add (D.cycles_deriv μ m t)
    exact ⟨_,hp.sub hq,sub_nonpos.mpr (D.log_derivative_bound μ hN ht m)⟩
  have hi (t) (ht : t ∈ interior (Icc (0:ℝ) 1)) := hd t (interior_subset ht).1
  have hm : AntitoneOn f (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => (hd _ ht.1).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht => (hi t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => (hi t ht).choose_spec.1.deriv.le.trans (hi t ht).choose_spec.2)
  have h := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have he : D.paths μ m 0 = 0 := by simp [paths]
  have he' : D.cycles μ m 0 = 0 := by simp [cycles]
  have he'' : D.cycles μ m 1 = D.penalty μ m := by simp [cycles,penalty]
  simpa only [f,he,he',he'',D.seriesA_init μ,log_one,mul_zero,add_zero,sub_zero,sub_nonpos] using h

end Dimer

end Matching

end FengWangKac.Boltzmann
