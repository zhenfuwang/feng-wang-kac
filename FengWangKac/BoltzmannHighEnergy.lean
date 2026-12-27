import FengWangKac.BoltzmannLocalUnique
import FengWangKac.EnergyTail

/-! # Exponentially small tails of the invariant product Gaussian -/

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
local notation "Eₙ" => FengWangKac.energy

def bellScale (C a : ℝ) := C + a⁻¹

def tailLevel (C a : ℝ) := energyThreshold (bellScale C a) - 1

theorem bellScale_pos (hC : 0 < C) (ha : 0 < a) : 0 < bellScale C a :=
  add_pos hC (inv_pos.mpr ha)

theorem tailLevel_pos (hC : 0 < C) (ha : 0 < a) : 0 < tailLevel C a :=
  sub_pos.mpr (energyThreshold_gt_one (bellScale_pos hC ha))

theorem bell_upper (hC : 0 < C) (ha : 0 < a) (v : Velocity) :
    bell C a v ≤ bellScale C a * exp (-‖v‖^2 / bellScale C a) := by
  have hl := bellScale_pos hC ha
  refine mul_le_mul (le_add_of_nonneg_right (inv_pos.mpr ha).le)
    (exp_le_exp.mpr ?_) (exp_pos _).le hl.le
  rw [neg_div,neg_mul,neg_le_neg_iff,div_le_iff₀ hl,bellScale,mul_add,mul_right_comm a _ a⁻¹]
  rw [mul_inv_cancel₀ ha.ne',one_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem profile_energy (hC : 0 < C) (ha : 0 < a) :
    Integrable (fun V : Configuration n => Eₙ V * profile C a V) := by
  have hl := bellScale_pos hC ha
  have ht : 0 < 2 * energyTilt (bellScale C a) := by unfold energyTilt; positivity
  have hi := tiltedDensity_of_gaussian hl ((gaussian_integrable_velocity ha).const_mul C)
    (ae_of_all _ fun v => mul_nonneg hC.le (exp_pos _).le) (ae_of_all _ (bell_upper hC ha))
  have he := tensorDensity_integrable (N := n) hi.1
  rw [tensorDensity_tilted] at he
  refine (he.div_const (2 * energyTilt (bellScale C a))).mono'
    (FengWangKac.continuous_energy.aestronglyMeasurable.mul
      (profile_integrable C ha).1) ?_
  filter_upwards with V
  have hE := (Nat.cast_nonneg n).trans (energy_ge_count V)
  have hp := profile_nonneg hC.le a V
  rw [Real.norm_of_nonneg (mul_nonneg hE hp),le_div_iff₀' ht,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
    (add_one_le_exp _)) hp

theorem profile_tail (hC : 0 < C) (ha : 0 < a) (n : ℕ) :
    let S := lowEnergy (tailLevel C a) n
    (∫ V in Sᶜ, profile C a V) ≤ exp (-2 * (n:ℝ)) ∧
    (∫ V in Sᶜ, Eₙ V * profile C a V) ≤
      exp (-2 * (n:ℝ)) / energyTilt (bellScale C a) := by
  intro S
  have he : Sᶜ = energyTail (energyThreshold (bellScale C a)) n := by
    ext V
    simp only [S,lowEnergy,tailLevel,energyTail,mem_compl_iff,mem_setOf_eq,not_le]
  rw [he]
  exact energy_tail_of_gaussian (bellScale_pos hC ha)
    ((gaussian_integrable_velocity ha).const_mul C)
    (ae_of_all _ fun _ => mul_nonneg hC.le (exp_pos _).le) (ae_of_all _ (bell_upper hC ha))
    (ae_of_all _ (profile_nonneg hC.le a)) (profile_integrable C ha) (.refl _)

end FengWangKac.Boltzmann
