import FengWangKac.BoltzmannSmearOperator
import FengWangKac.BoltzmannCutoffReference

/-! # Pointwise evolution of the Gaussian convolution and joint measurability -/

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

def thermalTest (ha : 0 < a) (v : Velocity) : UnitTest := by
  refine ⟨fun w => exp (-(1/(2*a))*‖v-w‖^2),by fun_prop,fun w => ?_⟩
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (sq_nonneg _))

theorem smear_mean (ha : 0 < a) (μ : Measure Velocity) (v : Velocity) :
    smear a μ v = thermalScale a * meanTest μ (thermalTest ha v).val := by
  unfold smear thermal bell
  rw [integral_const_mul]
  rfl

def smearCurve (a : ℝ) (m : ℝ → Measure Velocity) (t : ℝ) := smear a (m (max t 0))

def smearDerivative (b : Angular) (a : ℝ) (m : ℝ → Measure Velocity) (t : ℝ) :=
  smearRate b a (m (max t 0))

theorem smearCurve_eq (a : ℝ) (m : ℝ → Measure Velocity) (ht : 0 ≤ t) :
    smearCurve a m t = smear a (m t) := by rw [smearCurve,max_eq_left ht]

theorem smearDerivative_eq (b : Angular) (a : ℝ) (m : ℝ → Measure Velocity) (ht : 0 ≤ t) :
    smearDerivative b a m t = smearRate b a (m t) := by rw [smearDerivative,max_eq_left ht]

namespace MeasureEquation

theorem smear_time (h : MeasureEquation b m) (ha : 0 < a) (v : Velocity) :
    Continuous (fun t => smearCurve a m t v) := by
  simp only [smearCurve,smear_mean ha]
  exact continuous_const.mul ((h.continuous (thermalTest ha v)).comp_continuous
    (continuous_id.max continuous_const) (fun t => le_max_right t 0))

theorem rate_time (h : MeasureEquation b m) (hb : b.Cutoff) (ha : 0 < a) (v : Velocity) :
    Continuous (fun t => smearDerivative b a m t v) := by
  simp only [smearDerivative,smearRate,smear_mean ha]
  exact continuous_const.mul ((continuous_const.mul
    ((h.gain_continuous hb (thermalTest ha v)).comp_continuous
      (continuous_id.max continuous_const) (fun t => le_max_right t 0))).sub
    (continuous_const.mul ((h.continuous (thermalTest ha v)).comp_continuous
      (continuous_id.max continuous_const) (fun t => le_max_right t 0))))

theorem measurable_smear (h : MeasureEquation b m) (ha : 0 < a) :
    Measurable (Function.uncurry (smearCurve a m)) := by
  refine measurable_uncurry_of_continuous_of_measurable (h.smear_time ha) ?_
  intro t
  haveI := h.prob _ (le_max_right t 0)
  exact (smear_continuous ha).measurable

theorem measurable_rate (h : MeasureEquation b m) (hb : b.Cutoff) (ha : 0 < a) :
    Measurable (Function.uncurry (smearDerivative b a m)) := by
  refine measurable_uncurry_of_continuous_of_measurable (h.rate_time hb ha) ?_
  intro t
  haveI := h.prob _ (le_max_right t 0)
  haveI := gainLaw_prob (μ := m (max t 0)) (ν := m (max t 0)) hb
  exact measurable_const.mul ((smear_continuous ha).measurable.sub
    (smear_continuous ha).measurable)

theorem smear_differential (h : MeasureEquation b m) (ha : 0 < a)
    (ht : 0 ≤ t) (v : Velocity) : HasDerivWithinAt (fun s => smearCurve a m s v)
      (smearDerivative b a m t v) (Ici 0) t := by
  rw [smearDerivative_eq b a m ht,smearRate,smear_mean ha,smear_mean ha,
    ← mul_sub,mul_left_comm]
  have he (s : ℝ) (hs : 0 ≤ s) : smearCurve a m s v =
      thermalScale a * meanTest (m s) (thermalTest ha v).val := by
    rw [smearCurve_eq a m hs,smear_mean ha]
  exact ((h.derivative (thermalTest ha v) _ ht).const_mul (thermalScale a)).congr
    (fun s hs => he s hs) (he t ht)

end MeasureEquation

end FengWangKac.Boltzmann
