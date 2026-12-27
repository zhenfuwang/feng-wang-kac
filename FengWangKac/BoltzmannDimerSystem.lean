import FengWangKac.BoltzmannDimerTrace

/-! # Closed finite system for the marked matching polynomials -/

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

variable (D) (μ) [IsProbabilityMeasure μ]

theorem seriesB_base (s : ℝ) (x : Velocity) : D.seriesB μ s 0 x = D.single x := by
  rw [seriesB,egf_zero,D.mB_step μ 0,D.mA_zero μ]
  simp

theorem seriesC_base (s : ℝ) (x y : Velocity) :
    D.seriesC μ s 0 x y = D.single x * D.single y := by
  rw [seriesC,egf_zero,D.mC_step μ 0,D.mB_step μ 0,D.mA_zero μ]
  simp

theorem seriesD_base (s : ℝ) (x y : Velocity) :
    D.seriesD μ s 0 x y = D.single x * D.single y + D.edge (x,y) := by
  rw [seriesD,egf_zero,D.mD_step μ 0,D.mB_step μ 0,D.mA_zero μ]
  simp

theorem seriesB_step (hN : 0 < N) (s : ℝ) (m : ℕ) (x : Velocity) :
    D.seriesB μ s (m+1) x = D.single x * D.seriesA μ s (m+1) +
      s * D.act μ (D.seriesB μ s m) x := by
  rw [seriesB,funext (fun j => D.mB_step μ j x),egf_add,egf_scale,
    egf_shift hN s m (fun j => D.act μ (D.mB μ j) x),
    D.egf_act s m μ (D.mB_test μ)]
  rfl

theorem seriesC_step (hN : 0 < N) (s : ℝ) (m : ℕ) (x y : Velocity) :
    D.seriesC μ s (m+1) x y = D.single x * D.seriesB μ s (m+1) y +
      s * D.act μ (fun z => D.seriesD μ s m y z) x := by
  rw [seriesC,funext (fun j => D.mC_step μ j x y),egf_add,egf_scale,
    egf_shift hN s m (fun j => D.act μ (fun z => D.mD μ j y z) x),
    D.egf_act s m μ (F := fun j z => D.mD μ j y z) (fun j =>
      (D.mD_test μ j).comp (measurable_const.prodMk measurable_id))]
  rfl

theorem seriesD_step (hN : 0 < N) (s : ℝ) (m : ℕ) (x y : Velocity) :
    D.seriesD μ s (m+1) x y = D.single x * D.seriesB μ s (m+1) y +
      D.edge (x,y) * D.seriesA μ s (m+1) +
      s * D.act μ (fun z => D.seriesC μ s m z y) x := by
  rw [seriesD,funext (fun j => D.mD_step μ j x y),egf_add,egf_add,egf_scale,egf_scale,
    egf_shift hN s m (fun j => D.act μ (fun z => D.mC μ j z y) x),
    D.egf_act s m μ (F := fun j z => D.mC μ j z y) (fun j =>
      (D.mC_test μ j).comp (measurable_id.prodMk measurable_const))]
  rfl

end Dimer

end Matching

end FengWangKac.Boltzmann
