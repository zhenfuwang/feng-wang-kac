import FengWangKac.BoltzmannBKWExcess

/-! # The projected collision kernel and the quartic polynomial in the BKW equation -/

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

def quartic (T : ℝ) (v : Velocity) := (‖v‖^4 - 10*T*‖v‖^2 + 15*T^2)/4

theorem shape_polynomial (v w : Velocity) :
    shape (v,w) =
      (‖v‖^4/4 - ‖v‖^2*‖w‖^2) + ‖w‖^4/4 + ⟪w,v⟫_ℝ^2/2 := by
  simp only [shape,imbalance,gram,real_inner_comm w v]
  ring

theorem shape_integral (h : Admissible T) (v : Velocity) :
    (∫ w, shape (v,w) ∂thermalLaw h.pos) = quartic T v := by
  have hi := (thermal_proxy h.pos).integrable_energy
  have hj := ((thermal_proxy h.pos).powers 4).integrable
  have hk := (thermal_proxy h.pos).finite_energy.inner_squared v
  have hl := (integrable_const (μ := thermalLaw h.pos) (‖v‖^4/4)).sub'
    (hi.const_mul (‖v‖^2))
  simp_rw [shape_polynomial]
  rw [integral_add (hl.add'' (hj.div_const 4)) (hk.div_const 2),
    integral_add hl (hj.div_const 4),integral_sub (integrable_const _) (hi.const_mul _),
    integral_div,integral_div,integral_div,integral_const_mul,integral_const,
    (thermal_moments h.pos).1,(thermal_moments h.pos).2,thermal_inner h.pos,quartic]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  ring

theorem operator (h : Admissible T) (hb : b.Cutoff) (v : Velocity) :
    Q (full b 0) (density T) (density T) v =
      b.betaTwo * linearTerm T^2 * thermal T 0 v * quartic T v := by
  rw [Q,← shape_integral h,PositiveDensity.integral_law,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [← excess_product h.positive,excess_mass h hb,product]
  ring

theorem projection_formula (h : Admissible T) (hb : b.Cutoff) (v : Velocity) :
    projection (full b 0) (density T) v =
      b.betaTwo * linearTerm T^2 * quartic T v / factor T (‖v‖^2) := by
  rw [projection_eq h.positive,operator h hb,density]
  have hm := (thermal_density h.pos 0).pos v
  have hp := h.factor_pos (sq_nonneg ‖v‖)
  field_simp

end FengWangKac.Boltzmann.BKW
