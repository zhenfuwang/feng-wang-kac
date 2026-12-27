import FengWangKac.BoltzmannBKWSolution
import FengWangKac.BoltzmannAdditiveRate

/-! # Integrable time decay of the centered Bobylev–Krook–Wu kernel -/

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

def amplitude (r : ℝ) := 3*(1-r)/(r*(5*r-3))

theorem amplitude_pos (h : Admissible r) : 0 < amplitude r :=
  div_pos (mul_pos (by norm_num) (sub_pos.mpr h.2))
    (mul_pos h.pos (by linarith only [h.1]))

theorem coefficient (h : Admissible T) :
    linearTerm T / constantTerm T = (1-T)/(T*(5*T-3)) := by
  have hp := h.pos
  have hl : 0 < 5*T-3 := by linarith only [h.1]
  unfold constantTerm linearTerm
  field_simp

theorem ratio_decay (h : Admissible r) (b : Angular) (ht : 0 ≤ t) :
    3*(b.betaTwo*(linearTerm (temp r b t) / constantTerm (temp r b t))) ≤
      amplitude r * b.betaTwo * exp (-(1/4)*b.betaTwo*t) := by
  have hu := h.evolves b ht
  have hr := h.lower b ht
  have hp' := hu.pos
  have hp := h.pos
  have hl : 0 < 5*r-3 := by linarith only [h.1]
  have he : r*(5*r-3) ≤ temp r b t*(5*temp r b t-3) := by gcongr
  rw [coefficient hu]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hu.2.le) (by positivity) he) b.second_pos.le)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  unfold amplitude temp
  rw [show -(b.betaTwo/4) = -(1/4)*b.betaTwo by ring]
  ring

theorem kernel_decay (h : Admissible r) (hb : b.Cutoff) (ht : 0 ≤ t) (v w : Velocity) :
    |centered (full b 0) (curve r b t) (v,w)| ≤
      amplitude r * b.betaTwo * exp (-(1/4)*b.betaTwo*t) * (linearEnergy v+linearEnergy w) := by
  have hu := h.evolves b ht
  have he : Sums.Expected (hu.positive.law : Measure Velocity) (fun v => ‖v‖^2) 3 :=
    ⟨Integrable.of_integral_ne_zero (hu.energy.trans_ne (by norm_num)),hu.energy.le⟩
  refine (centered_energy hu.positive he
    (mul_pos b.second_pos (div_pos hu.linear_pos hu.constant_pos)).le (excess_bound hu hb) v w).trans
    (mul_le_mul_of_nonneg_right (ratio_decay h b ht) ?_)
  unfold linearEnergy
  positivity

end FengWangKac.Boltzmann.BKW
