import FengWangKac.RotationLogDifferentiation

/-!
# Nonlinear angular Hessian comparison

The correction in the pointwise inequality integrates to zero for a
tangent weight. The estimate uses ordinary ordered angular second
derivatives of a positive function and of the logarithm of its square.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.Rotation

open LogComparison

variable {ρ g : Velocity → ℝ}

private theorem avg_grid (h : Weight ρ) (A : Fin 3 → Fin 3 → Velocity → ℝ)
    (hc : ∀ i j, Continuous (A i j)) :
    Integrable (fun x => ρ x * (∑ i, ∑ j, A i j x)) ∧
      (∫ x, ρ x * (∑ i, ∑ j, A i j x)) = ∑ i, ∑ j, avg ρ (A i j) := by
  have hi (i j : Fin 3) : Integrable (fun x => ρ x * A i j x) :=
    (h.smooth.continuous.mul (hc i j)).integrable_of_hasCompactSupport h.compact.mul_right
  have hs (i : Fin 3) : Integrable (fun x => ∑ j, ρ x * A i j x) :=
    integrable_finset_sum _ fun j _ => hi i j
  simp only [Finset.mul_sum,avg]
  refine ⟨integrable_finset_sum _ (fun i _ => hs i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hs i)]
  exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ (fun j _ => hi i j)

theorem Weight.log_comparison (h : Weight ρ) (hg : ContDiff ℝ ∞ g) (hp : ∀ x, 0 < g x) :
    8 * (∑ i, ∑ j, avg ρ (fun x => (X i (X j g) x) ^ 2)) ≤
      5 * (∑ i, ∑ j, avg ρ (fun x =>
        g x ^ 2 * (X i (X j (fun z => log (g z ^ 2))) x) ^ 2)) := by
  obtain ⟨ia,ha⟩ := avg_grid h (fun i j x => X i (X j g) x ^ 2)
    (fun i j => (X_smooth i (X_smooth j hg)).continuous.pow 2)
  obtain ⟨ib,hb⟩ := avg_grid h (fun i j x => g x ^ 2 * X i (X j (logSquare g)) x ^ 2)
    (fun i j => (hg.continuous.pow 2).mul
      ((X_smooth i (X_smooth j (LogComparison.smooth hg hp))).continuous.pow 2))
  obtain ⟨ic,hc⟩ := avg_grid h (fun i j => X i (correction g i j))
    (fun i j => (X_smooth i (correction_smooth hg hp i j)).continuous)
  have hz : (∑ i, ∑ j, avg ρ (X i (correction g i j))) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      h.avg_X i (correction_smooth hg hp i j)
  have ht := integral_mono (ia.const_mul 8) ((ib.const_mul 5).add'' (ic.const_mul 4))
  rw [integral_add (ib.const_mul 5) (ic.const_mul 4),integral_const_mul,integral_const_mul,
    integral_const_mul,ha,hb,hc,hz,mul_zero,add_zero] at ht
  refine ht fun x => ?_
  have hu := mul_le_mul_of_nonneg_left (pointwise hg hp x) (h.nonneg x)
  rw [mul_add,mul_left_comm (ρ x) (8:ℝ),mul_left_comm (ρ x) (5:ℝ),
    mul_left_comm (ρ x) (4:ℝ)] at hu
  exact hu

end FengWangKac.Rotation
