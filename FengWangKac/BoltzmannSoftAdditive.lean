import FengWangKac.BoltzmannSoftProduction
import FengWangKac.BoltzmannAdditiveRate

/-! # Additive centering under a bound on the active relative speeds -/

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

theorem softScale_pos (hm : 0 < m) (hL : 0 < L) : 0 < softScale m L := by
  unfold softScale
  positivity

/-- A rate vanishes outside a region where the radial factor is bounded by a
constant at small speeds. Large speeds cost at most quadratic growth. -/
def ActiveBound (W : Rate) (γ D : ℝ) : Prop :=
  ∀ p : Pair, speed p ≤ 1 → (∃ σ, W (p,σ) ≠ 0) → radialFactor γ (speed p) ≤ D

def softCoefficient (a m L B D : ℝ) :=
  (D+2)*(softScale m L*B) + softBound a m L B

theorem RegularSlice.coefficient_pos (h : RegularSlice f a m L) (hB : 0 < B) (hD : 0 ≤ D) :
    0 < softCoefficient a m L B D :=
  add_pos_of_pos_of_nonneg (mul_pos (by positivity) (mul_pos
    (softScale_pos h.floor h.bound_pos) hB)) (softBound_nonneg h.temperature h.bound_pos.le hB.le)

theorem ActiveBound.excess_bound (hd : ActiveBound W γ D)
    (hb : b.Folded) (hγ : γ ≤ 0) (hD : 0 ≤ D) (h : RegularSlice f a m L)
    (hw : ∀ z, W z ≤ full b γ z) (ha : Axial W) (hi : W.pair.Bounded K)
    (v w : Velocity) :
    |excess W f (v,w)| ≤ (D+2)*(softScale m L*b.betaTwo)*(linearEnergy v+linearEnergy w) := by
  have hc := mul_nonneg (softScale_nonneg m L) b.second_pos.le
  have hs : 1 ≤ linearEnergy v + linearEnergy w := by
    unfold linearEnergy
    linarith only [sq_nonneg ‖v‖,sq_nonneg ‖w‖]
  by_cases he : ∃ σ, W ((v,w),σ) ≠ 0
  · refine (h.excess_bound hb hw ha hi (v,w)).trans ?_
    rw [mul_comm (D+2),mul_assoc _ (D+2)]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rcases le_total (speed (v,w)) 1 with hr | hr
    · exact (hd (v,w) hr he).trans ((le_add_of_nonneg_right two_pos.le).trans
        (le_mul_of_one_le_right (by positivity) hs))
    refine (radialFactor_large hγ hr).trans ((speed_sq _).trans ?_)
    rw [add_mul]
    refine le_add_of_nonneg_of_le (mul_nonneg hD (zero_le_one.trans hs)) ?_
    exact mul_le_mul_of_nonneg_left (by unfold energy linearEnergy; dsimp only; linarith) two_pos.le
  push_neg at he
  simp only [excess,he,zero_mul,integral_zero,abs_zero]
  exact mul_nonneg (mul_nonneg (by positivity) hc) (zero_le_one.trans hs)

theorem RegularSlice.centered_bound (h : RegularSlice f a m L) (hb : b.Folded)
    (hl : -3 ≤ γ) (hγ : γ ≤ 0) (hD : 0 ≤ D) (hd : ActiveBound W γ D)
    (hw : ∀ z, W z ≤ full b γ z) (ha : Axial W) (hi : W.pair.Bounded K)
    (v w : Velocity) :
    |centered W f (v,w)| ≤ softCoefficient a m L b.betaTwo D*(linearEnergy v+linearEnergy w) := by
  have hp (v : Velocity) : |projection W f v| ≤ softBound a m L b.betaTwo * linearEnergy v := by
    rw [← angularProjection_eq h.density h.continuous ha hi]
    exact h.projection_bound hb hw hl hγ v
  rw [centered]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (hd.excess_bound hb hγ hD h hw ha hi v w) (hp v))) (hp w)).trans_eq ?_)
  unfold softCoefficient
  ring

end FengWangKac.Boltzmann
