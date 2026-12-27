import FengWangKac.BoltzmannBKWEnvelope
import FengWangKac.BoltzmannThermalMoments

/-! # Mass, momentum and energy of the explicit Maxwell solutions -/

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

namespace Admissible

theorem test (h : Admissible T) (ψ : Velocity → ℝ) :
    (∫ v, ψ v * density T v) = ∫ v, ψ v * factor T (‖v‖^2) ∂thermalLaw h.pos := by
  rw [PositiveDensity.integral_law]
  apply integral_congr_ae
  filter_upwards with v
  unfold density
  ring

theorem mass (h : Admissible T) : ∫ v, density T v = 1 := by
  have he := h.test (fun _ => 1)
  simp only [one_mul] at he
  rw [he]
  have hi := (thermal_proxy h.pos).integrable_energy
  unfold factor
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,
    (thermal_moments h.pos).1,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have hp := h.pos
  unfold constantTerm linearTerm
  field_simp
  ring

theorem positive (h : Admissible T) : PositiveDensity (density T) := ⟨h.pos_density,h.mass⟩

theorem energy (h : Admissible T) :
    (∫ v, ‖v‖^2 ∂velocityLaw (density T)) = 3 := by
  have hi := (thermal_proxy h.pos).integrable_energy
  have hj := ((thermal_proxy h.pos).powers 4).integrable
  rw [velocityLaw_integral h.positive,h.test]
  have he (v : Velocity) : ‖v‖^2 * factor T (‖v‖^2) =
      constantTerm T * ‖v‖^2 + linearTerm T * ‖v‖^4 := by unfold factor; ring
  simp_rw [he]
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    (thermal_moments h.pos).1,(thermal_moments h.pos).2]
  have hp := h.pos
  unfold constantTerm linearTerm
  field_simp
  ring

theorem temperature_one (h : Admissible T) : temperature (velocityLaw (density T)) = 1 := by
  rw [temperature,h.energy]
  norm_num

theorem centered (h : Admissible T) :
    (∫ v, v ∂velocityLaw (density T)) = 0 := by
  rw [velocityLaw,integral_withDensity_eq_integral_toReal_smul₀
    h.positive.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.pos_density _).le]
  have he (v : Velocity) : density T (-v) = density T v := by
    simp [density,thermal,bell]
  have hh := integral_neg_eq_self (μ := volume) (fun v => density T v • v)
  simp only [he,smul_neg,integral_neg] at hh
  ext i
  have hi := congrArg (fun x : Velocity => x i) hh
  simp only [PiLp.neg_apply] at hi
  simp only [PiLp.zero_apply]
  linarith only [hi]

theorem gaussian (h : Admissible r) (b : Angular) (hT : 0 ≤ T) :
    GaussianCurve (curve r b) T (lowerScale r) (upperScale r) (1/4) (1/(2*r)) :=
  ⟨hT,curve_measurable r b,fun _ ht => (h.evolves b ht.1).positive,
    fun _ ht => density_bounds h (h.evolves b ht.1) (h.lower b ht.1)⟩

theorem datum (h : Admissible r) : GaussianDatum (density r) (upperScale r) (1/4) := by
  have hg := density_bounds h h le_rfl
  exact ⟨hg.upper_pos,hg.decay,h.positive.integrable,h.mass,
    ae_of_all _ fun v => ⟨(h.pos_density v).le,hg.upper v⟩⟩

end Admissible

end FengWangKac.Boltzmann.BKW
