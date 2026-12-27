import FengWangKac.BoltzmannMaxwellEnvelope

/-! # Parameters of the Bobylev–Krook–Wu profiles -/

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

def Admissible (T : ℝ) := 3/5 < T ∧ T < 1

def temp (r : ℝ) (b : Angular) (t : ℝ) := 1-(1-r)*exp (-(b.betaTwo/4)*t)

def constantTerm (T : ℝ) := (5*T-3)/(2*T)
def linearTerm (T : ℝ) := (1-T)/(2*T^2)
def factor (T x : ℝ) := constantTerm T + linearTerm T * x
def density (T : ℝ) (v : Velocity) := thermal T 0 v * factor T (‖v‖^2)
def curve (r : ℝ) (b : Angular) (t : ℝ) := density (temp r b t)

theorem temp_zero (r : ℝ) (b : Angular) : temp r b 0 = r := by simp [temp]
theorem curve_zero (r : ℝ) (b : Angular) : curve r b 0 = density r := by rw [curve,temp_zero]

theorem temp_derivative (r : ℝ) (b : Angular) (t : ℝ) :
    HasDerivAt (temp r b) (b.betaTwo*(1-temp r b t)/4) t := by
  have h := ((((hasDerivAt_id' t).const_mul (-(b.betaTwo/4))).exp).const_mul (1-r)).const_sub 1
  convert h using 1
  unfold temp
  ring

theorem temp_limit (hb : b.Folded) (r t : ℝ) :
    Tendsto (fun ε => temp r (angleCut b ε) t) (𝓝[>] (0:ℝ)) (𝓝 (temp r b t)) :=
  (((Real.continuous_exp.tendsto _).comp
    (((angleCut_limit hb).div_const 4).neg.mul_const t)).const_mul (1-r)).const_sub 1

namespace Admissible

theorem pos (h : Admissible T) : 0 < T := by linarith only [h.1]

theorem lower (h : Admissible r) (b : Angular) (ht : 0 ≤ t) : r ≤ temp r b t := by
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg b.second_pos.le (by norm_num : (0:ℝ) ≤ 4))) ht)
  unfold temp
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h.2.le)]

theorem evolves (h : Admissible r) (b : Angular) (ht : 0 ≤ t) : Admissible (temp r b t) :=
  ⟨h.1.trans_le (h.lower b ht),sub_lt_self _ (mul_pos (sub_pos.mpr h.2) (exp_pos _))⟩

theorem constant_pos (h : Admissible T) : 0 < constantTerm T :=
  div_pos (by linarith only [h.1]) (mul_pos two_pos h.pos)

theorem constant_le (h : Admissible T) : constantTerm T ≤ 1 := by
  rw [constantTerm,div_le_iff₀ (mul_pos two_pos h.pos)]
  linarith only [h.2]

theorem constant_mono (hr : Admissible r) (h : r ≤ T) : constantTerm r ≤ constantTerm T := by
  rw [constantTerm,constantTerm,div_le_div_iff₀ (mul_pos two_pos hr.pos)
    (mul_pos two_pos (hr.pos.trans_le h))]
  nlinarith only [h]

theorem linear_pos (h : Admissible T) : 0 < linearTerm T :=
  div_pos (sub_pos.mpr h.2) (mul_pos two_pos (sq_pos_of_pos h.pos))

theorem linear_le (h : Admissible T) : linearTerm T ≤ 2 := by
  rw [linearTerm,div_le_iff₀ (mul_pos two_pos (sq_pos_of_pos h.pos))]
  nlinarith only [h.1]

theorem factor_lower (h : Admissible T) (hx : 0 ≤ x₁) : constantTerm T ≤ factor T x₁ :=
  le_add_of_nonneg_right (mul_nonneg h.linear_pos.le hx)

theorem factor_upper (h : Admissible T) (hx : 0 ≤ x₁) : factor T x₁ ≤ 1+2*x₁ :=
  add_le_add h.constant_le (mul_le_mul_of_nonneg_right h.linear_le hx)

theorem factor_pos (h : Admissible T) (hx : 0 ≤ x₁) : 0 < factor T x₁ :=
  h.constant_pos.trans_le (h.factor_lower hx)

theorem pos_density (h : Admissible T) (v : Velocity) : 0 < density T v :=
  mul_pos ((thermal_density h.pos 0).pos v) (h.factor_pos (sq_nonneg _))

end Admissible

end FengWangKac.Boltzmann.BKW
