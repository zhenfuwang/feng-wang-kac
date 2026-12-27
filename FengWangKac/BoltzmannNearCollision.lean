import FengWangKac.BoltzmannNearTurn

/-! # Controlling both outgoing velocities under a change of partner -/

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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}

theorem near_collision (v w z : Velocity) :
    ∃ R : Orthogonal, R (incoming (v,w)) = incoming (v,z) ∧ ∀ σ : Direction,
      ‖(outgoing (v,z) (turn R σ)).1 - (outgoing (v,w) σ).1‖ ≤ 5*‖z-w‖ ∧
      ‖(outgoing (v,z) (turn R σ)).2 - (outgoing (v,w) σ).2‖ ≤ 5*‖z-w‖ := by
  obtain ⟨R,hR,he⟩ := near_turn_pair (v,w) (v,z)
  refine ⟨R,hR,fun σ => ?_⟩
  have hh := he σ
  rw [show relative (v,z)-relative (v,w) = -(z-w) by simp only [relative]; module,norm_neg] at hh
  let y := speed (v,z) • (turn R σ : Velocity) - speed (v,w) • (σ : Velocity)
  have hy : ‖y‖ ≤ 9*‖z-w‖ := hh
  have hx : center (v,z)-center (v,w) = (2:ℝ)⁻¹ • (z-w) := by
    simp only [center]
    module
  have ht : 0 < (2:ℝ)⁻¹ := by norm_num
  simp only [outgoing,assemble]
  constructor
  · rw [show center (v,z) + (2:ℝ)⁻¹ • (speed (v,z) • (turn R σ : Velocity)) -
        (center (v,w) + (2:ℝ)⁻¹ • (speed (v,w) • (σ : Velocity))) =
        (2:ℝ)⁻¹ • ((z-w)+y) by unfold y; rw [smul_add,← hx]; module]
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    linarith only [hy,norm_add_le (z-w) y]
  rw [show center (v,z) - (2:ℝ)⁻¹ • (speed (v,z) • (turn R σ : Velocity)) -
      (center (v,w) - (2:ℝ)⁻¹ • (speed (v,w) • (σ : Velocity))) =
      (2:ℝ)⁻¹ • ((z-w)-y) by unfold y; rw [smul_sub,← hx]; module]
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  linarith only [hy,norm_sub_le (z-w) y]

theorem LogSlice.near_density (h : LogSlice f c C a A L) (hR : 1 ≤ R)
    (hv : ‖v‖ ≤ R) (hz : ‖z-v‖ ≤ 5*R⁻¹) : f v ≤ exp (35*L) * f z := by
  have hr := one_pos.trans_le hR
  have hl := h.logControl.nonneg
  have hs : ‖z‖ ≤ 6*R := by
    linarith only [norm_le_norm_sub_add z v,hz,hv,inv_le_one_of_one_le₀ hR,hR]
  have hh (x : Velocity) (hx : ‖x‖ ≤ 6*R) : x ∈ energyBall ((7*R)^2) := by
    change 1+‖x‖^2 ≤ _
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2,
      pow_le_pow_left₀ zero_le_one hR 2]
  have he := h.logControl.increment (one_le_pow₀ (by linarith : 1 ≤ 7*R))
    (hh z hs) (hh v (by linarith))
  rw [Real.sqrt_sq (by positivity)] at he
  have hd := (abs_le.mp he).1
  have hk := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ L*(7*R))
  rw [show L*(7*R)*(5*R⁻¹) = 35*L by field_simp; ring] at hk
  apply (Real.log_le_log_iff (h.density.pos v) (mul_pos (exp_pos _) (h.density.pos z))).mp
  rw [Real.log_mul (exp_pos _).ne' (h.density.pos z).ne',Real.log_exp]
  change -(L*(7*R)*‖z-v‖) ≤ log (f z) - log (f v) at hd
  linarith only [hd,hk]

end FengWangKac.Boltzmann
