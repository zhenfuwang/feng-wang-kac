import FengWangKac.BoltzmannSoftMoments
import FengWangKac.BoltzmannSoftAngular
import FengWangKac.BoltzmannAdditiveEnergy

/-! # Uniform small-speed and full radial estimates for soft potentials -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

open Sums MomentGrowth

theorem radialFactor_small (hγ : -3 ≤ γ) (hr : 0 ≤ r) (hs : r ≤ R) :
    radialFactor γ r ≤ R^(γ+4)*(r^2)⁻¹ := by
  rcases hr.eq_or_lt with he | hp
  · simp [radialFactor,← he]
  have hh := rpow_le_rpow hp.le hs (by linarith only [hγ] : 0 ≤ γ+4)
  rw [rpow_add hp,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast] at hh
  rw [radialFactor,← div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos hp)]
  exact le_trans (le_of_eq (by ring)) hh

theorem radialFactor_large (hγ : γ ≤ 0) (hr : 1 ≤ r) : radialFactor γ r ≤ r^2 :=
  mul_le_of_le_one_left (sq_nonneg _) (rpow_le_one_of_one_le_of_nonpos hr hγ)

theorem radialFactor_global (hl : -3 ≤ γ) (hγ : γ ≤ 0) (p : Pair) :
    radialFactor γ (speed p) ≤ singular 1 (relative p) + 2 * energy p := by
  rcases le_total (speed p) 1 with hs | hs
  · have he : relative p ∈ Metric.closedBall (0:Velocity) 1 :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hs)
    rw [singular,indicator_of_mem he]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg two_pos.le (energy_nonneg p)))
    simpa only [Real.one_rpow,one_mul] using radialFactor_small hl (speed_nonneg p) hs
  exact (radialFactor_large hγ hs).trans ((speed_sq p).trans
    (le_add_of_nonneg_left (singular_nonneg _ _)))

def radialConstant (a L : ℝ) := inverseMass a L + 2*(1+L*(3*a))

theorem radialConstant_pos (ha : 0 < a) (hL : 0 ≤ L) : 0 < radialConstant a L :=
  add_pos_of_nonneg_of_pos (inverseMass_nonneg ha hL) (by positivity)

theorem RegularSlice.radial_bound (h : RegularSlice f a m L) (hl : -3 ≤ γ) (hγ : γ ≤ 0)
    (v : Velocity) :
    Expected (velocityLaw f) (fun w => radialFactor γ ‖v-w‖) (radialConstant a L * linearEnergy v) := by
  haveI := velocityLaw_prob h.density
  have he := ((Expected.const (velocityLaw f) (‖v‖^2)).add h.energy_bound).scale two_pos.le
  refine (((h.singular_bound one_pos v).add he).mono (by simp only [radialFactor,relative]; fun_prop)
    (fun _ => radialFactor_nonneg _ (norm_nonneg _)) (fun w => radialFactor_global hl hγ (v,w))).trans ?_
  have hp := inverseMass_nonneg h.temperature h.bound_pos.le
  have hh := mul_nonneg h.bound_pos.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h.temperature.le)
  unfold radialConstant linearEnergy
  linarith only [mul_nonneg hp (sq_nonneg ‖v‖),mul_nonneg hh (sq_nonneg ‖v‖)]

theorem RegularSlice.radial_near (h : RegularSlice f a m L) (hR : 0 < R) (hl : -3 ≤ γ)
    (v : Velocity) :
    Expected (velocityLaw f) ((Metric.closedBall v R).indicator
      (fun w => radialFactor γ ‖v-w‖)) (inverseMass a L * R^(γ+5)) := by
  refine (((h.singular_bound hR v).scale (rpow_nonneg hR.le (γ+4))).mono
    (Measurable.indicator (by unfold radialFactor; fun_prop) Metric.isClosed_closedBall.measurableSet)
    (fun _ => indicator_nonneg (fun _ _ => radialFactor_nonneg _ (norm_nonneg _)) _) ?_).trans ?_
  · intro w
    by_cases hw : w ∈ Metric.closedBall v R
    · have hd : ‖v-w‖ ≤ R := by rwa [← dist_eq_norm,dist_comm,← Metric.mem_closedBall]
      have hv : v-w ∈ Metric.closedBall (0:Velocity) R := by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact hd
      rw [indicator_of_mem hw,singular,indicator_of_mem hv]
      exact radialFactor_small hl (norm_nonneg _) hd
    rw [indicator_of_notMem hw]
    exact mul_nonneg (rpow_nonneg hR.le _) (singular_nonneg _ _)
  rw [show γ+5 = γ+4+1 by ring,Real.rpow_add_one hR.ne']
  exact le_of_eq (by ring)

end FengWangKac.Boltzmann
