import FengWangKac.BoltzmannSquarePair

/-! # Quadratic log gain and the two powers of relative speed on small balls -/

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

def closePair (ρ : ℝ) (p : Pair) : ℝ := if speed p ≤ ρ then 1 else 0

theorem closePair_measurable (ρ : ℝ) : Measurable (closePair ρ) :=
  Measurable.ite (measurableSet_le continuous_speed.measurable measurable_const)
    measurable_const measurable_const

theorem closePair_range (ρ : ℝ) (p : Pair) : closePair ρ p ∈ Icc 0 1 := by
  unfold closePair
  split <;> simp

theorem closePair_swap (ρ : ℝ) (p : Pair) : closePair ρ p.swap = closePair ρ p := by
  rw [closePair,closePair,speed_swap]

theorem closePair_sq (ρ : ℝ) (p : Pair) : closePair ρ p ^ 2 = closePair ρ p := by
  unfold closePair
  split <;> simp

theorem closePair_mem (ρ : ℝ) (v w : Velocity) :
    closePair ρ (v,w) = (Metric.closedBall v ρ).indicator (fun _ => (1:ℝ)) w := by
  classical
  have he : w ∈ Metric.closedBall v ρ ↔ speed (v,w) ≤ ρ := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]; rfl
  simp only [closePair,indicator,he]

def gainConstant (m L B : ℝ) := (softScale m L^2/2)*B

theorem gainConstant_nonneg (m L : ℝ) (hB : 0 ≤ B) : 0 ≤ gainConstant m L B :=
  mul_nonneg (by positivity) hB

theorem SoftPart.square_bound (h : SoftPart b γ W K) (hf : RegularSlice f a m L)
    (p : Pair) :
    |squareGainLog W f p| ≤ (softScale m L^2/2) * radialFactor γ (speed p) * speed p^2 *
        b.betaTwo := by
  rw [squareGainLog,← Real.norm_eq_abs,← b.second_integral (incoming p),← integral_const_mul]
  exact norm_integral_le_of_norm_le ((b.second_integrable _).const_mul _)
    (ae_of_all _ (hf.log_square_bound h.folded h.dominated p))

theorem SoftPart.square_near (h : SoftPart b γ W K) (hW : BelowSpeed W ρ)
    (hf : RegularSlice f a m L) (hr : ρ ≤ 1) (p : Pair) :
    squareGainLog W f p ≤ gainConstant m L b.betaTwo * ρ * closePair ρ p := by
  rcases le_or_gt (speed p) ρ with hp|hp
  · rw [closePair,if_pos hp,mul_one]
    have he := radialFactor_times_speed h.lower (speed_nonneg p) (hp.trans hr)
    have hh := (mul_le_mul_of_nonneg_right he (speed_nonneg p)).trans
      ((one_mul _).trans_le hp)
    refine (le_abs_self _).trans ((h.square_bound hf p).trans ?_)
    rw [gainConstant,mul_right_comm _ b.betaTwo ρ]
    apply mul_le_mul_of_nonneg_right _ b.second_pos.le
    rw [sq (speed p),← mul_assoc _ (speed p),mul_assoc _ (radialFactor _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have he (σ : Direction) : W (p,σ) = 0 := hW _ hp
  simp [squareGainLog,he,closePair,not_le.mpr hp]

end FengWangKac.Boltzmann
