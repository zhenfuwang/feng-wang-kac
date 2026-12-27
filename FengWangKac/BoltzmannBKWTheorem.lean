import FengWangKac.BoltzmannBKWDecay
import FengWangKac.BoltzmannMaxwellTheorem

/-! # Uniform inverse particle entropy for the Bobylev–Krook–Wu solutions -/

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

def rateConstant (r : ℝ) :=
  exp (amplitude r * linearConstant (upperScale r) (1/4) / (1/4))-1

theorem rateConstant_pos (h : Admissible r) : 0 < rateConstant r := by
  have hp := amplitude_pos h
  have hu := linearConstant_pos (density_bounds h h le_rfl).upper_pos
    (show (0:ℝ) < 1/4 by norm_num)
  exact sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))

theorem cutoff_rate (h : Admissible r) (hb : b.Cutoff) (hn : 2 ≤ n)
    {X : ℝ → Configuration n → ℝ}
    (hX : CutoffSolution (full b 0) (density r) C a X) (ha : 0 < a) (ht : 0 ≤ t) :
    EntropyPair (X t) (tensorDensity (curve r b t)) ∧
      normalizedEntropy (X t) (tensorDensity (curve r b t)) ≤ rateConstant r/(n:ℝ) := by
  rw [← curve_zero r b] at hX
  exact hX.additive_rate ha (h.gaussian b ht) hn (maxwell_frequency hb) (h.solves hb t)
    (amplitude_pos h) b.second_pos (by norm_num : (0:ℝ) < 1/4)
    (fun _ hs => kernel_decay h hb hs.1)

/-- The only parameter in the entropy constant is the initial temperature. -/
theorem uniform_rate (h : Admissible r) (hb : b.Folded) (hn : 2 ≤ n) :
    0 < rateConstant r ∧ MaxwellSolution b (density r) (curve r b) ∧
    UniformEntropy (fun t => h.datum.solution hn hb (le_refl 0) t) (curve r b) (rateConstant r) := by
  refine ⟨rateConstant_pos h,h.solution hb,
    h.datum.uniform_maxwell_limit hn hb (U := fun ε => curve r (angleCut b ε))
      (h.solution hb).density (fun _ ht => curve_limit h hb ht) ?_⟩
  intro ε he X hX t ht
  exact cutoff_rate h he.cutoff hn hX h.datum.decay ht

end FengWangKac.Boltzmann.BKW
