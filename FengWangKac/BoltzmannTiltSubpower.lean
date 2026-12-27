import FengWangKac.BoltzmannTiltNumerical

/-! # Subpolynomial bounds for the logarithmic radius and exponential factors -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

def Subpower (u : ℕ → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∀ᶠ n in atTop, PowerBound n (u n) p

namespace Subpower

variable {U V : ℕ → ℝ}

theorem constant (ha : 0 ≤ a) : Subpower (fun _ => a) :=
  fun _ hp => (scalePow_eventually hp a).mono fun _ h => ⟨ha,h⟩

theorem mono (hu : Subpower U) (hv : ∀ᶠ n in atTop, 0 ≤ V n ∧ V n ≤ U n) :
    Subpower V := by
  intro p hp
  filter_upwards [hu _ hp,hv] with n he hh
  exact he.lower hh.1 hh.2

theorem mul (hu : Subpower U) (hv : Subpower V) :
    Subpower (fun n => U n * V n) := by
  intro p hp
  filter_upwards [hu _ (half_pos hp),hv _ (half_pos hp)] with n he hh
  simpa only [add_halves] using he.mul hh

theorem add (hu : Subpower U) (hv : Subpower V) :
    Subpower (fun n => U n + V n) := by
  intro p hp
  filter_upwards [hu _ (half_pos hp),hv _ (half_pos hp),scalePow_eventually (half_pos hp) 2]
    with n he hh hd
  refine ⟨add_nonneg he.nonneg hh.nonneg,(add_le_add he.le hh.le).trans ?_⟩
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hd (scalePow_pos _ _).le).trans_eq
    ((scalePow_mul _ _ _).trans (by rw [add_halves]))

theorem pow (hu : Subpower U) (m : ℕ) : Subpower (fun n => U n ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using constant (zero_le_one : (0:ℝ) ≤ 1)
  | succ m ih => simpa only [pow_succ] using ih.mul hu

theorem square_exp (h : ∀ᶠ n in atTop, U n ^ 2 ≤ C * log n) :
    Subpower (fun n => exp (U n)) := by
  intro p hp
  have hc : Tendsto (fun n : ℕ => (p/960)^2 * log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  filter_upwards [h,hc.eventually (eventually_ge_atTop C),eventually_ge_atTop 1] with n he ht hn
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  refine ⟨(exp_pos _).le,exp_le_exp.mpr (le_of_sq_le_sq ?_ (by positivity))⟩
  exact he.trans ((mul_le_mul_of_nonneg_right ht hl).trans_eq (by ring))

theorem radius_exp (ha : 0 < a) (C : ℝ) :
    Subpower (fun n => exp (C * logRadius a n)) := by
  refine square_exp (C := C^2*(1+4/a)*2) ?_
  filter_upwards [eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 1)] with n hn hl
  change 1 ≤ log (n:ℝ) at hl
  rw [mul_pow,logRadius_sq ha hn,← mul_assoc,mul_assoc _ 2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem radius (ha : 0 < a) : Subpower (logRadius a) := by
  refine (radius_exp ha 1).mono (Eventually.of_forall fun n => ⟨sqrt_nonneg _,?_⟩)
  rw [one_mul]
  linarith only [Real.add_one_le_exp (logRadius a n)]

end Subpower

end Tilt

end Matching

end FengWangKac.Boltzmann
