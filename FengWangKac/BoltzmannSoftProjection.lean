import FengWangKac.BoltzmannSoftRadial
import FengWangKac.BoltzmannSoftAngleTail

/-! # Projection of the soft angular integrals and separation of the two cutoff errors -/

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

open Sums

theorem angularProjection_integral (hf : PositiveDensity f) (W : Rate) (v : Velocity) :
    angularProjection W f v = ∫ w, angularExcess W f (v,w) ∂velocityLaw f :=
  (velocityLaw_integral hf _).symm

theorem soft_pair_measurable (hm : Measurable f) (W : Rate) (v : Velocity) :
    Measurable (fun w => angularExcess W f (v,w)) :=
  (measurable_angularExcess hm W).comp (measurable_const.prodMk measurable_id)

def softBound (a m L B : ℝ) := softScale m L * B * radialConstant a L

theorem softBound_nonneg (ha : 0 < a) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    0 ≤ softBound a m L B :=
  mul_nonneg (mul_nonneg (softScale_nonneg _ _) hB) (radialConstant_pos ha hL).le

namespace RegularSlice

theorem projection_finite (h : RegularSlice f a m L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (hl : -3 ≤ γ) (hγ : γ ≤ 0) (v : Velocity) :
    Integrable (fun w => angularExcess W f (v,w)) (velocityLaw f) := by
  have hi := (h.radial_bound hl hγ v).scale (mul_nonneg (softScale_nonneg m L) b.second_pos.le)
  refine hi.integrable.mono' (soft_pair_measurable h.continuous.measurable W v).aestronglyMeasurable ?_
  filter_upwards with w
  exact (Real.norm_eq_abs _).trans_le (h.excess_abs hb hw (v,w))

theorem projection_bound (h : RegularSlice f a m L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (hl : -3 ≤ γ) (hγ : γ ≤ 0) (v : Velocity) :
    |angularProjection W f v| ≤ softBound a m L b.betaTwo * linearEnergy v := by
  have hi := (h.radial_bound hl hγ v).scale (mul_nonneg (softScale_nonneg m L) b.second_pos.le)
  rw [angularProjection_integral h.density,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi.integrable ?_).trans (hi.le.trans_eq ?_)
  · filter_upwards with w
    exact (Real.norm_eq_abs _).trans_le (h.excess_abs hb hw (v,w))
  rw [softBound,mul_assoc (softScale m L * b.betaTwo)]

theorem pair_error (h : RegularSlice f a m L) (he : GoodCut b ε) (γ : ℝ) (v w : Velocity) :
    |angularExcess (full b γ) f (v,w) - angularExcess (cutoff b γ ε) f (v,w)| ≤
      softScale m L * angleTail b ε * radialFactor γ ‖v-w‖ +
      (2 * (softScale m L * b.betaTwo)) * (Metric.closedBall v ε).indicator
        (fun y => radialFactor γ ‖v-y‖) w := by
  have hr := radialFactor_nonneg γ (norm_nonneg (v-w))
  have hp := softScale_nonneg m L
  have ht := angleTail_nonneg b ε
  have hβ := b.second_pos
  by_cases hw : w ∈ Metric.closedBall v ε
  · rw [indicator_of_mem hw]
    refine (abs_sub _ _).trans ((add_le_add
      (h.excess_abs he.folded (W := full b γ) (fun _ => le_rfl) (v,w))
      (h.excess_abs he.folded (cutoff_le b γ ε) (v,w))).trans ?_)
    rw [two_mul,add_mul]
    exact le_add_of_nonneg_left (by positivity)
  have hs : ε ≤ speed (v,w) := by
    change ε ≤ ‖v-w‖
    rw [← dist_eq_norm,dist_comm]
    exact (lt_of_not_ge (mt Metric.mem_closedBall.mpr hw)).le
  rw [indicator_of_notMem hw,mul_zero,add_zero]
  exact h.excess_angle_tail he hs γ

end RegularSlice

end FengWangKac.Boltzmann
