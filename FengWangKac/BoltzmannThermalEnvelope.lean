import FengWangKac.BoltzmannTranslateIntegral

/-! # Absorbing the quadratic heat-kernel prefactor into any wider Gaussian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
open InnerProductSpace
variable {a' : ℝ}

theorem affine_exp_bound {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : D < C) :
    (A+B*x) * exp (-C*x) ≤ (A+B/(C-D)) * exp (-D*x) := by
  have hp := sub_pos.mpr hd
  have he : exp (-D*x) = exp ((C-D)*x)*exp (-C*x) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  rw [add_mul,mul_add (B/(C-D)),← mul_assoc (B/(C-D)) (C-D),div_mul_cancel₀ B hp.ne']
  nlinarith [div_nonneg hb hp.le,mul_nonneg ha (mul_nonneg hp.le hx)]

open ShortHeat

def heatLoss (a a' : ℝ) :=
  1 + 3/a + (1/a^2)/(1/(2*a)-1/(2*a'))

theorem thermal_gap (ha : 0 < a) (ha' : a < a') : 1/(2*a') < 1/(2*a) :=
  one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem heatLoss_pos (ha : 0 < a) (ha' : a < a') : 0 < heatLoss a a' := by
  have h := sub_pos.mpr (thermal_gap ha ha')
  unfold heatLoss
  positivity

theorem thermal_major (ha : 0 < a) (v : Velocity) :
    major (a/2) v = thermalScale a * ((1+3/a+(1/a^2)*‖v‖^2)*exp (-(1/(2*a))*‖v‖^2)) := by
  rw [major,← thermal_kernel ha,thermal,bell,sub_zero,score_sq]
  have he : ‖v‖^2/(4*(a/2)^2) = 1/a^2*‖v‖^2 := by
    field_simp
    ring
  rw [he,mul_div_cancel₀ a (by norm_num : (2:ℝ) ≠ 0)]
  ring

def heatRatio (a a' : ℝ) := thermalScale a * heatLoss a a' / thermalScale a'

theorem heatRatio_pos (ha : 0 < a) (ha' : a < a') : 0 < heatRatio a a' :=
  div_pos (mul_pos (thermalScale_pos ha) (heatLoss_pos ha ha')) (thermalScale_pos (ha.trans ha'))

theorem thermal_wider (ha : 0 < a) (ha' : a < a') (v w : Velocity) :
    major (a/2) (v-w) ≤ heatRatio a a' * thermal a' w v := by
  rw [thermal_major ha,heatRatio,thermal,bell,← mul_assoc (_ / _) (thermalScale a'),
    div_mul_cancel₀ _ (thermalScale_pos (ha.trans ha')).ne',mul_assoc (thermalScale a)]
  exact mul_le_mul_of_nonneg_left
    (affine_exp_bound (sq_nonneg _) (by positivity) (by positivity) (thermal_gap ha ha'))
    (thermalScale_pos ha).le

end FengWangKac.Boltzmann
