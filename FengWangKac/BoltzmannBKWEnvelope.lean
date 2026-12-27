import FengWangKac.BoltzmannBKWProfile
import FengWangKac.BoltzmannThermalEnvelope

/-! # Uniform two-sided Gaussian bounds for the Bobylev–Krook–Wu family -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann.BKW


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {x₁ y₁ : ℝ}

def lowerScale (r : ℝ) := thermalScale 1 * constantTerm r
def upperScale (r : ℝ) := 9*thermalScale r

theorem thermal_antitone (hr : 0 < r) (h : r ≤ T) : thermalScale T ≤ thermalScale r := by
  unfold thermalScale
  gcongr

theorem density_continuous (T : ℝ) : Continuous (density T) := by
  unfold density factor
  exact (continuous_thermal _ _).mul (continuous_const.add (continuous_const.mul
    (continuous_norm.pow 2)))

theorem density_continuousAt (h : Admissible T) (v : Velocity) :
    ContinuousAt (fun s => density s v) T := by
  have hp := h.pos
  unfold density factor thermal bell thermalScale constantTerm linearTerm
  fun_prop (disch := positivity)

theorem curve_measurable (r : ℝ) (b : Angular) : Measurable (Function.uncurry (curve r b)) := by
  unfold Function.uncurry curve density factor thermal bell thermalScale constantTerm linearTerm temp
  fun_prop

theorem curve_limit (h : Admissible r) (hb : b.Folded) (ht : 0 ≤ t) (v : Velocity) :
    Tendsto (fun ε => curve r (angleCut b ε) t v) (𝓝[>] (0:ℝ)) (𝓝 (curve r b t v)) :=
  (density_continuousAt (h.evolves b ht) v).tendsto.comp (temp_limit hb r t)

theorem density_lower (hr : Admissible r) (h : Admissible T) (hl : r ≤ T) (v : Velocity) :
    bell (lowerScale r) (1/(2*r)) v ≤ density T v := by
  have hp := thermalScale_pos h.pos
  rw [density,thermal,sub_zero,bell,bell,lowerScale,mul_right_comm]
  refine mul_le_mul (mul_le_mul (thermal_antitone h.pos h.2.le) ?_ (exp_pos _).le hp.le)
    ((hr.constant_mono hl).trans (h.factor_lower (sq_nonneg _))) hr.constant_pos.le
    (mul_nonneg hp.le (exp_pos _).le)
  have hx := hr.pos
  gcongr

theorem density_upper (hr : Admissible r) (h : Admissible T) (hl : r ≤ T) (v : Velocity) :
    density T v ≤ bell (upperScale r) (1/4) v := by
  have hp := thermalScale_pos hr.pos
  have hp' := h.pos
  have hi := affine_exp_bound (sq_nonneg ‖v‖) zero_le_one two_pos.le
    (show (1:ℝ)/4 < 1/2 by norm_num)
  rw [show (1:ℝ)+2/(1/2-1/4) = 9 by norm_num] at hi
  rw [density,thermal,sub_zero,bell,bell,upperScale,mul_assoc,mul_comm (exp _),mul_comm 9,
    mul_assoc]
  refine mul_le_mul (thermal_antitone hr.pos hl) (le_trans ?_ hi)
    (mul_nonneg (h.factor_pos (sq_nonneg _)).le (exp_pos _).le) hp.le
  have hu := h.2.le
  refine mul_le_mul (h.factor_upper (sq_nonneg _)) ?_ (exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) (sq_nonneg _)
  gcongr
  linarith

theorem density_bounds (hr : Admissible r) (h : Admissible T) (hl : r ≤ T) :
    TwoGaussians (density T) (lowerScale r) (upperScale r) (1/4) (1/(2*r)) := by
  have hp := hr.pos
  exact ⟨mul_pos (thermalScale_pos one_pos) hr.constant_pos,
    mul_pos (by norm_num) (thermalScale_pos hp),by norm_num,by positivity,
    density_lower hr h hl,density_upper hr h hl⟩

end FengWangKac.Boltzmann.BKW
