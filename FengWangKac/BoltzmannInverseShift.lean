import FengWangKac.BoltzmannSmearInversion

/-! # Fourier multipliers for first and repeated spatial increments -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

theorem phase_shift (r : ℝ) : ‖phase r - 1‖ ≤ 2*|r| := by
  by_cases hr : |r| ≤ 1
  · have hz : ‖(↑(-r) : ℂ)*Complex.I‖ = |r| := by simp
    exact (Complex.norm_exp_sub_one_le (hz.trans_le hr)).trans_eq (by rw [hz])
  refine (norm_sub_le _ _).trans ?_
  rw [phase_norm,norm_one]
  linarith only [hr]

theorem wave_shift (ξ z : Velocity) : ‖wave ξ (-z) - 1‖ ≤ 2*‖ξ‖*‖z‖ := by
  refine (phase_shift _).trans ?_
  rw [inner_neg_left,abs_neg,real_inner_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

def waveShift (φ : Velocity → ℂ) (z ξ : Velocity) := (wave ξ (-z)-1)*φ ξ

theorem waveShift_integrable (h : Integrable φ₁ ν) (z : Velocity) :
    Integrable (waveShift φ₁ z) ν := by
  change Integrable (fun ξ => (wave ξ (-z)-1)*φ₁ ξ) ν
  simp only [sub_mul,one_mul]
  exact (wave_multiplier h z).sub h

theorem inverseWave_shift (h : Integrable φ₁ ν) (v z : Velocity) :
    inverseWave ν φ₁ (v+z) - inverseWave ν φ₁ v = inverseWave ν (waveShift φ₁ z) v := by
  rw [inverseWave,inverseWave,inverseWave,
    ← integral_sub (wave_multiplier h _) (wave_multiplier h _)]
  exact integral_congr_ae (ae_of_all _ fun ξ => by
    dsimp only
    rw [neg_add,wave_add,waveShift]
    ring)

theorem inverseWave_sub (h : Integrable φ₁ ν) (v w : Velocity) :
    inverseWave ν φ₁ v - inverseWave ν φ₁ w = inverseWave ν (waveShift φ₁ (v-w)) w := by
  simpa using inverseWave_shift h w (v-w)

def frequencyWeight (φ : Velocity → ℂ) (ξ : Velocity) := (1+2*‖ξ‖)^2*‖φ ξ‖

theorem inverseWave_norm (h : Expected ν P C) (he : ∀ ξ, ‖φ₁ ξ‖ ≤ P ξ)
    (v : Velocity) : ‖inverseWave ν φ₁ v‖ ≤ C := by
  refine (norm_integral_le_of_norm_le h.integrable ?_).trans h.le
  filter_upwards with ξ
  rw [norm_mul,wave_norm,one_mul]
  exact he ξ

theorem inverseWave_zero (h : Expected ν (frequencyWeight φ₁) C)
    (v : Velocity) : ‖inverseWave ν φ₁ v‖ ≤ C :=
  inverseWave_norm h (fun ξ => le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))) v

theorem inverseWave_first (h : Expected ν (frequencyWeight φ₁) C)
    (v z : Velocity) : ‖inverseWave ν (waveShift φ₁ z) v‖ ≤ C*‖z‖ := by
  rw [mul_comm]
  refine inverseWave_norm (h.scale (norm_nonneg z)) (fun ξ => ?_) v
  rw [waveShift,norm_mul,frequencyWeight]
  refine (mul_le_mul_of_nonneg_right (wave_shift ξ z) (norm_nonneg _)).trans ?_
  rw [mul_comm _ ‖z‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg (2*‖ξ‖),norm_nonneg ξ]) (norm_nonneg _)) (norm_nonneg _)

theorem inverseWave_second (h : Expected ν (frequencyWeight φ₁) C)
    (v z w : Velocity) : ‖inverseWave ν (waveShift (waveShift φ₁ z) w) v‖ ≤ C*‖z‖*‖w‖ := by
  rw [mul_comm _ ‖w‖,mul_comm C]
  refine inverseWave_norm ((h.scale (norm_nonneg z)).scale (norm_nonneg w)) (fun ξ => ?_) v
  rw [waveShift,waveShift,norm_mul,norm_mul,frequencyWeight]
  have he := mul_le_mul (wave_shift ξ w)
    (mul_le_mul_of_nonneg_right (wave_shift ξ z) (norm_nonneg (φ₁ ξ)))
    (by positivity) (by positivity)
  refine he.trans ?_
  calc
    _ = ‖w‖ * (‖z‖ * ((2*‖ξ‖)^2 * ‖φ₁ ξ‖)) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

end FengWangKac.Boltzmann
