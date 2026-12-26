import FengWangKac.EmpiricalBasic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Removing the test normalization

Multiplying a bounded continuous observable by a fixed scalar rescales
the deviation threshold. This identifies convergence of the normalized
tests with convergence for every bounded continuous observable.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped Topology BoundedContinuousFunction

namespace FengWangKac

variable {F : ∀ n, Configuration n → ℝ} {f φ : Velocity → ℝ} {N : ℕ} {B ε : ℝ}

theorem empiricalAverage_div (φ : Velocity → ℝ) (B : ℝ) (V : Configuration N) :
    empiricalAverage (fun v => φ v / B) V = empiricalAverage φ V / B := by
  rw [empiricalAverage,empiricalAverage,← Finset.sum_div]
  ring

theorem EmpiricalConvergence.bounded (h : EmpiricalConvergence F f) (hc : Continuous φ)
    (hb : ∀ v, |φ v| ≤ B) (hε : 0 < ε) :
    Tendsto (fun n => ∫ V in {V : Configuration n | ε ≤ |empiricalAverage φ V - ∫ v, φ v * f v|},
      F n V) atTop (𝓝 0) := by
  let C := |B| + 1
  have hC : 0 < C := by unfold C; positivity
  let ψ := fun v => φ v / C
  have hu (v) : |ψ v| ≤ 1 := by
    rw [show ψ v = φ v / C from rfl,abs_div,abs_of_pos hC,div_le_iff₀ hC,one_mul]
    exact (hb v).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  have he : (∫ v, ψ v * f v) = (∫ v, φ v * f v) / C := by
    simp only [ψ,div_mul_eq_mul_div,integral_div]
  refine (h ψ (hc.div_const _) hu _ (div_pos hε hC)).congr' (Eventually.of_forall fun n => ?_)
  have hs : {V : Configuration n | ε / C ≤ |empiricalAverage ψ V - ∫ v, ψ v * f v|} =
      {V | ε ≤ |empiricalAverage φ V - ∫ v, φ v * f v|} := by
    ext V
    simp only [Set.mem_setOf_eq,he]
    rw [show empiricalAverage ψ V = empiricalAverage φ V / C from empiricalAverage_div φ C V,
      ← sub_div,abs_div,abs_of_pos hC,div_le_div_iff_of_pos_right hC]
  rw [hs]

theorem empirical_iff_boundedContinuous :
    EmpiricalConvergence F f ↔
      ∀ φ : Velocity →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => ∫ V in {V : Configuration n |
          ε ≤ |empiricalAverage φ V - ∫ v, φ v * f v|}, F n V) atTop (𝓝 0) := by
  constructor
  · intro h φ ε hε
    exact h.bounded φ.continuous (B := ‖φ‖) (fun v => φ.norm_coe_le_norm v) hε
  intro h φ hc hb ε hε
  let ψ : Velocity →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨φ,hc⟩ 2 (by
    intro x y
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans ((add_le_add (hb x) (hb y)).trans_eq (by norm_num)))
  exact h ψ ε hε

end FengWangKac
