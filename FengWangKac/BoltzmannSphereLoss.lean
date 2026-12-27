import FengWangKac.BoltzmannHardSphereKernel
import FengWangKac.BoltzmannHardReference

/-! # The hard-sphere loss bound for a nonnegative law of finite energy -/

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

structure KineticBound (f : Velocity → ℝ) (E : ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ f v
  mass : ∫ v, f v = 1
  integrable : Integrable (fun v => f v * ‖v‖^2)
  energy : (∫ v, f v * ‖v‖^2) ≤ E

namespace KineticBound

theorem density_int (h : KineticBound f E) : Integrable f :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

theorem first_int (h : KineticBound f E) : Integrable (fun v => f v * ‖v‖) := by
  refine (h.density_int.add'' h.integrable).mono'
    (h.density_int.1.mul measurable_id.norm.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg v) (norm_nonneg _))]
  have hx : ‖v‖ ≤ 1 + ‖v‖^2 := by nlinarith [sq_nonneg (‖v‖-1)]
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hx (h.nonneg v)

theorem first_bound (h : KineticBound f E) : (∫ v, f v * ‖v‖) ≤ √E := by
  let m := ∫ v, f v * ‖v‖
  have hi := h.first_int.const_mul (2*m)
  have hj := h.density_int.const_mul (m^2)
  have hv (v : Velocity) : 2*m * (f v * ‖v‖) ≤ f v * ‖v‖^2 + m^2 * f v := by
    linarith only [mul_nonneg (h.nonneg v) (sq_nonneg (‖v‖-m))]
  have he := integral_mono hi (h.integrable.add'' hj) hv
  rw [integral_const_mul,integral_add h.integrable hj,integral_const_mul,h.mass] at he
  exact Real.le_sqrt_of_sq_le (by unfold m at he; linarith only [he,h.energy])

theorem pair_loss_bound (h : KineticBound f E) (v w : Velocity) :
    -(full hardSphere 1).pair.generator (product f f) (v,w) ≤
      f v * (‖v‖ * f w + f w * ‖w‖) := by
  let p := (v,w)
  have hp : 0 ≤ product f f p := mul_nonneg (h.nonneg _) (h.nonneg _)
  have hg := pair_loss_nonneg (W := full hardSphere 1) h.nonneg
    (hard_integrable hardSphere_cutoff zero_lt_one p)
  rw [hard_frequency hardSphere zero_lt_one,hardSphere_mass,Real.rpow_one,mul_one] at hg
  refine hg.trans ((mul_le_mul_of_nonneg_right (norm_sub_le v w) hp).trans_eq ?_)
  dsimp [p,product]
  ring

theorem loss_bound (h : KineticBound f E) (v : Velocity) :
    -Q (full hardSphere 1) f f v ≤ (‖v‖ + √E) * f v := by
  have hi := h.density_int.const_mul ‖v‖
  have hj := h.first_int
  have hp := h.nonneg v
  rw [Q]
  by_cases hm : Integrable (fun w => (full hardSphere 1).pair.generator (product f f) (v,w))
  · rw [← integral_neg]
    refine (integral_mono hm.neg ((hi.add'' hj).const_mul (f v)) (h.pair_loss_bound v)).trans ?_
    rw [integral_const_mul,integral_add hi hj,integral_const_mul,h.mass,mul_one,mul_comm (f v)]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl h.first_bound) hp
  rw [integral_undef hm,neg_zero]
  positivity

end KineticBound
end FengWangKac.Boltzmann
