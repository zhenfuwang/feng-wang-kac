import FengWangKac.BoltzmannLateTime

/-! # Normalized Maxwellians with arbitrary mean and temperature -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}
variable {E c₀ C₀ a₀ A₀ c₁ A₁ : ℝ}
variable {τ : ℝ}

def thermalScale (τ : ℝ) := ((2*π*τ) ^ (3/2:ℝ))⁻¹
def thermal (τ : ℝ) (w v : Velocity) := bell (thermalScale τ) (1/(2*τ)) (v-w)

theorem thermalScale_pos (hτ : 0 < τ) : 0 < thermalScale τ := by
  unfold thermalScale
  positivity

theorem thermal_density (hτ : 0 < τ) (w : Velocity) : PositiveDensity (thermal τ w) := by
  refine ⟨fun v => mul_pos (thermalScale_pos hτ) (exp_pos _),?_⟩
  have hd : 0 < 1/(2*τ) := by positivity
  rw [show thermal τ w = fun v => bell (thermalScale τ) (1/(2*τ)) (v-w) from rfl,
    integral_sub_right_eq_self (f := bell (thermalScale τ) (1/(2*τ))) w]
  unfold bell
  rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm hd,
    show π / (1/(2*τ)) = 2*π*τ by rw [div_div_eq_mul_div,div_one]; ring,thermalScale,finrank_euclideanSpace_fin]
  push_cast
  exact inv_mul_cancel₀ (by positivity)

theorem thermal_equilibrium (τ : ℝ) (w : Velocity) : Equilibrium (thermal τ w) :=
  shifted_equilibrium _ _ _

theorem continuous_thermal (τ : ℝ) (w : Velocity) : Continuous (thermal τ w) := by
  unfold thermal bell
  fun_prop

theorem shift_bounds (v w : Velocity) :
    ‖v‖^2 / 2 - ‖w‖^2 ≤ ‖v-w‖^2 ∧ ‖v-w‖^2 ≤ 2 * (‖v‖^2 + ‖w‖^2) := by
  have hu (x y : Velocity) : ‖x-y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
      (by nlinarith [sq_nonneg (‖x‖-‖y‖)])
  refine ⟨?_,hu v w⟩
  have hv := hu (v-w) (-w)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hv
  linarith only [hv]

theorem shifted_bounds (hC : 0 < C) (ha : 0 < a) (w : Velocity) :
    TwoGaussians (fun v => bell C a (v-w)) (C * exp (-2*a*‖w‖^2))
      (C * exp (a*‖w‖^2)) (a/2) (2*a) := by
  refine ⟨by positivity,by positivity,half_pos ha,by positivity,fun v => ?_,fun v => ?_⟩
  · rw [bell,bell,mul_assoc,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le
    linarith only [mul_le_mul_of_nonneg_left (shift_bounds v w).2 ha.le]
  rw [bell,bell,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le
  linarith only [mul_le_mul_of_nonneg_left (shift_bounds v w).1 ha.le]

theorem thermal_relaxation (hτ : 0 < τ) (w : Velocity) (hD : 0 ≤ D) (hδ : 0 < δ)
    (h : ∀ t, 0 ≤ t → velocityL1 (u t) (thermal τ w) ≤ D * exp (-δ*t)) :
    ∃ d M l L, ExponentialRelaxation u (thermal τ w) d M l L D δ :=
  ⟨_,_,_,_,thermal_equilibrium τ w,thermal_density hτ w,(continuous_thermal τ w).measurable,
    shifted_bounds (thermalScale_pos hτ) (by positivity : 0 < 1/(2*τ)) w,hD,hδ,h⟩

end FengWangKac.Boltzmann
