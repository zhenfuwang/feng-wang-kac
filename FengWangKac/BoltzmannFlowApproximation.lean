import FengWangKac.BoltzmannEuler

/-!
# An approximation uniform in the operator for arbitrary Hilbert space data

At time t > 0 start the implicit scheme from the resolvent at t/m.
Run m² steps of length t/m². The total error is at most 2‖x‖/√m,
including the error of changing the initial state.
-/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Form

variable {A B : Form E} {x y : E} {h s t : ℝ}

theorem step_unique (A : Form E) (hh : 0 ≤ h) (he : y + h • A.op y = x) :
    A.resolvent hh x = y := by
  let T := (A.coercive hh).continuousLinearEquivOfBilin
  have ht : y + h • A.op y = T y :=
    (A.coercive hh).unique_continuousLinearEquivOfBilin fun _ => rfl
  change T.symm x = y
  exact T.symm_apply_eq.mpr (he.symm.trans ht)

theorem flow_resolvent (A : Form E) (hh : 0 ≤ h) (t : ℝ) (x : E) :
    A.flow t (A.resolvent hh x) = A.resolvent hh (A.flow t x) := by
  symm
  apply A.step_unique
  rw [← A.commute,← map_smul,← map_add,A.step_eq]

theorem smoothed_error (A : Form E) (ht : 0 ≤ t) {m : ℕ} (hm : 0 < (m:ℝ)) (x : E) :
    ‖A.flow t x - A.flow t (A.resolvent (div_nonneg ht hm.le) x)‖^2 ≤ ‖x‖^2 / m := by
  rw [A.flow_resolvent]
  refine (A.residual_bound _ _).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (A.flow_smoothing ht x) hm.le

def approximation (A : Form E) (ht : 0 ≤ t) {m : ℕ} (hm : 0 < (m:ℝ)) (x : E) :=
  A.steps (div_nonneg (div_nonneg ht hm.le) hm.le) (m*m)
    (A.resolvent (div_nonneg ht hm.le) x)

theorem approximation_error (A : Form E) (ht : 0 ≤ t) {m : ℕ} (hm : 0 < (m:ℝ)) (x : E) :
    dist (A.flow t x) (A.approximation ht hm x) ≤ 2 * √(‖x‖^2 / m) := by
  let hh := div_nonneg ht hm.le
  let y := A.resolvent hh x
  have h₁ : dist (A.flow t x) (A.flow t y) ≤ √(‖x‖^2 / m) := by
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (A.smoothed_error ht hm x)
  have ht' : ((↑(m*m) : ℝ) * (t/m/m)) = t := by
    rw [Nat.cast_mul]
    field_simp
  have h₂ := A.euler (div_nonneg hh hm.le) (m*m) y
  rw [ht',div_mul_eq_mul_div] at h₂
  have hh' : dist (A.flow t y) (A.approximation ht hm x) ≤ √(‖x‖^2 / m) := by
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (h₂.trans
      (div_le_div_of_nonneg_right (A.smoothing hh x) hm.le))
  rw [two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add h₁ hh')

end Form
end FengWangKac.Boltzmann
