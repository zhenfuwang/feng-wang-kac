import FengWangKac.BoltzmannSplitError

/-! # The quadratic comparison profile and its exact Maxwell evolution -/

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

def anisotropy (μ : Measure Velocity) (ξ : Velocity) :=
  secondForm μ ξ - temperature μ * ‖ξ‖^2

def relaxation (b : Angular) (t : ℝ) := exp (-(3*b.betaTwo/4)*t)

def quadraticProfile (b : Angular) (a : ℝ) (μ : Measure Velocity) (t : ℝ) (ξ : Velocity) :=
  ((a+temperature μ)*‖ξ‖^2 + relaxation b t * anisotropy μ ξ)/2

theorem relaxation_pos (b : Angular) (t : ℝ) : 0 < relaxation b t := exp_pos _

theorem relaxation_le (b : Angular) (ht : 0 ≤ t) : relaxation b t ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) b.second_pos.le)
      (by norm_num))) ht)

theorem quadratic_initial (b : Angular) (a : ℝ) (μ : Measure Velocity) (ξ : Velocity) :
    quadraticProfile b a μ 0 ξ = (a*‖ξ‖^2 + secondForm μ ξ)/2 := by
  rw [quadraticProfile,relaxation,mul_zero,exp_zero,anisotropy]
  ring

theorem quadratic_floor (b : Angular) (a : ℝ) (μ : Measure Velocity) (ht : 0 ≤ t)
    (ξ : Velocity) : a*‖ξ‖^2/2 ≤ quadraticProfile b a μ t ξ := by
  unfold quadraticProfile anisotropy
  linarith only [mul_nonneg (relaxation_pos b t).le (secondForm_nonneg μ ξ),
    mul_nonneg (sub_nonneg.mpr (relaxation_le b ht))
      (mul_nonneg (temperature_nonneg μ) (sq_nonneg ‖ξ‖))]

theorem quadratic_continuous (h : HasEnergy μ) (b : Angular) (a t : ℝ) :
    Continuous (quadraticProfile b a μ t) := by
  have he := h.continuous
  unfold quadraticProfile anisotropy
  fun_prop

theorem quadratic_split (b : Angular) (a : ℝ) (μ : Measure Velocity) (t : ℝ)
    (ξ : Velocity) (σ : Direction) :
    splitDiff (quadraticProfile b a μ t) ξ σ =
      relaxation b t / 2 * splitDiff (secondForm μ) ξ σ := by
  unfold splitDiff quadraticProfile anisotropy
  rw [← split_energy ξ σ]
  ring

theorem quadratic_split_bound (h : HasEnergy μ) (b : Angular) (a t : ℝ)
    (ξ : Velocity) (σ : Direction) :
    splitDiff (quadraticProfile b a μ t) ξ σ ^ 2 ≤
      relaxation b t ^ 2 * (3*temperature μ/2)^2 * ‖ξ‖^4 * angularSpread (freqAxis ξ) σ := by
  rw [quadratic_split,mul_pow]
  exact (mul_le_mul_of_nonneg_left (split_second_bound h ξ σ) (sq_nonneg _)).trans_eq
    (by ring)

theorem quadratic_average [SFinite μ] (h : HasEnergy μ) (hb : b.Cutoff) (a t : ℝ)
    (ξ : Velocity) :
    b.mass * (∫ σ, splitDiff (quadraticProfile b a μ t) ξ σ ∂angleLaw b (freqAxis ξ)) =
      -(3*b.betaTwo/4)*relaxation b t*anisotropy μ ξ/2 := by
  simp only [quadratic_split,integral_const_mul,h.split_average hb,anisotropy]
  rw [← hb.mass_variance]
  ring

theorem quadratic_evolution [SFinite μ] (h : HasEnergy μ) (hb : b.Cutoff) (a t : ℝ)
    (ξ : Velocity) :
    HasDerivAt (fun s => quadraticProfile b a μ s ξ)
      (b.mass * ∫ σ, splitDiff (quadraticProfile b a μ t) ξ σ ∂angleLaw b (freqAxis ξ)) t := by
  rw [quadratic_average h hb]
  have hr : HasDerivAt (relaxation b) (-(3*b.betaTwo/4)*relaxation b t) t := by
    rw [mul_comm]
    simpa only [relaxation,mul_one] using
      ((hasDerivAt_id' t).const_mul (-(3*b.betaTwo/4))).exp
  exact ((hr.mul_const _).const_add _).div_const _

end FengWangKac.Boltzmann
