import FengWangKac.BoltzmannSplitMoment

/-! # Second-order angular cancellation without angular regularity or a hemisphere restriction -/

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
variable {d e' : Direction} {z : Velocity}

def angularSpread (e σ : Direction) := 1-dot e σ^2

theorem spread_nonneg (e σ : Direction) : 0 ≤ angularSpread e σ := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_dot e σ) 2
  rw [sq_abs,one_pow] at ht
  exact sub_nonneg.mpr ht

theorem spread_identity (e σ : Direction) :
    (‖(σ:Velocity)+e‖*‖(σ:Velocity)-e‖)^2 = 4*angularSpread e σ := by
  rw [mul_pow,norm_add_sq_real,norm_sub_sq_real,unit_norm,unit_norm,
    real_inner_comm (e:Velocity) (σ:Velocity),angularSpread,dot]
  ring

theorem split_second_bound (h : HasEnergy μ) (ξ : Velocity) (σ : Direction) :
    splitDiff (secondForm μ) ξ σ ^ 2 ≤
      (3*temperature μ)^2*‖ξ‖^4*angularSpread (freqAxis ξ) σ := by
  let e := freqAxis ξ
  have hd := pow_le_pow_left₀ (abs_nonneg _)
    (h.polar_difference (σ:Velocity) (e:Velocity)) 2
  rw [sq_abs] at hd
  rw [h.split_eq,mul_pow]
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq ?_
  rw [mul_assoc (3*temperature μ),mul_pow (3*temperature μ),spread_identity]
  unfold e
  ring

theorem spread_integrable (hb : b.Cutoff) (e : Direction) :
    Integrable (angularSpread e) (angleLaw b e) :=
  angle_integrable hb _ (continuous_const.sub ((continuous_dot e).pow 2))

theorem spread_mean (hb : b.Cutoff) (e : Direction) :
    (∫ σ, angularSpread e σ ∂angleLaw b e) = b.variance := angle_variance hb e

end FengWangKac.Boltzmann
