import FengWangKac.BoltzmannCrowding

/-! # Ball probabilities and exponential moments under a regular velocity law -/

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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

def ballFactor (a L : ℝ) := (π*4/3)*(thermalScale a*L)

theorem ballFactor_pos (ha : 0 < a) (hL : 0 < L) : 0 < ballFactor a L :=
  mul_pos (by positivity) (mul_pos (thermalScale_pos ha) hL)

theorem ShellDensity.ball (h : ShellDensity f a m L) (hr : 0 ≤ ρ) (v : Velocity) :
    Expected (h.density.law : Measure Velocity) (fun w => closePair ρ (v,w))
      (ballFactor a L * ρ^3) := by
  let C := thermalScale a*L
  have hm : Measurable (fun w => closePair ρ (v,w)) :=
    (closePair_measurable _).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable ((Metric.closedBall v ρ).indicator (fun _ => C)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall v ρ).measure_ne_top)
  have he (w : Velocity) : closePair ρ (v,w) * f w ≤
      (Metric.closedBall v ρ).indicator (fun _ => C) w := by
    rw [closePair_mem]
    by_cases hw : w ∈ Metric.closedBall v ρ
    · rw [indicator_of_mem hw,indicator_of_mem hw,one_mul]
      exact h.bounds.upper_const _
    rw [indicator_of_notMem hw,indicator_of_notMem hw,zero_mul]
  have hj : Integrable (fun w => closePair ρ (v,w) * f w) := by
    refine hi.mono' (hm.aestronglyMeasurable.mul h.density.integrable.1) ?_
    filter_upwards with w
    exact (Real.norm_of_nonneg (mul_nonneg (closePair_range _ _).1
      (h.density.pos w).le)).trans_le (he w)
  refine ⟨(velocityLaw_integrable h.density).mpr hj,?_⟩
  rw [PositiveDensity.integral_law]
  refine (integral_mono hj hi he).trans_eq ?_
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
    Measure.real,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  unfold ballFactor C
  ring

def crowdFactor (a L : ℝ) := exp 2 * ballFactor a L * 8

theorem crowdFactor_pos (ha : 0 < a) (hL : 0 < L) : 0 < crowdFactor a L :=
  mul_pos (mul_pos (exp_pos _) (ballFactor_pos ha hL)) (by norm_num)

theorem ShellDensity.close_exp (h : ShellDensity f a m L) (hr : 0 ≤ ρ) (v : Velocity) :
    Expected (h.density.law : Measure Velocity) (fun w => exp (2 * closePair (2*ρ) (v,w)))
      (exp (crowdFactor a L * ρ^3)) := by
  have hp := h.ball (mul_nonneg two_pos.le hr) v
  have hi := (Expected.const (h.density.law : Measure Velocity) 1).add (hp.scale (exp_pos 2).le)
  refine (hi.mono (measurable_const.mul ((closePair_measurable _).comp
    (measurable_const.prodMk measurable_id))).exp (fun _ => (exp_pos _).le) ?_).trans ?_
  · intro w
    by_cases hw : speed (v,w) ≤ 2*ρ <;> simp [closePair,hw]
  refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
  unfold crowdFactor
  ring

theorem RegularSlice.ball (h : RegularSlice f a m L) (hr : 0 ≤ ρ) (v : Velocity) :
    Expected (h.density.law : Measure Velocity) (fun w => closePair ρ (v,w))
      (ballFactor a L * ρ^3) :=
  ShellDensity.ball h.shellDensity hr v

theorem RegularSlice.close_exp (h : RegularSlice f a m L) (hr : 0 ≤ ρ) (v : Velocity) :
    Expected (h.density.law : Measure Velocity) (fun w => exp (2 * closePair (2*ρ) (v,w)))
      (exp (crowdFactor a L * ρ^3)) :=
  ShellDensity.close_exp h.shellDensity hr v

end FengWangKac.Boltzmann
