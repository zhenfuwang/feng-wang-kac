import FengWangKac.BoltzmannTiltSwitch

/-! # Powers of the particle number on the short time interval -/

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

/-- A common denominator for the time, the regularization radius and the Rényi threshold. -/
def scalePow (n : ℕ) (p : ℝ) := exp (p * (log (n:ℝ) / 960))

theorem scalePow_pos (n : ℕ) (p : ℝ) : 0 < scalePow n p := exp_pos _

theorem scalePow_mul (n : ℕ) (p q : ℝ) :
    scalePow n p * scalePow n q = scalePow n (p+q) := by
  rw [scalePow,scalePow,scalePow,← exp_add,add_mul]

theorem scalePow_inv (n : ℕ) (p : ℝ) : (scalePow n p)⁻¹ = scalePow n (-p) := by
  rw [scalePow,scalePow,neg_mul,exp_neg]

theorem scalePow_nat (n : ℕ) (p : ℝ) (m : ℕ) :
    scalePow n p ^ m = scalePow n (m*p) := by
  rw [scalePow,scalePow,← Real.exp_nat_mul,mul_assoc]

@[simp] theorem scalePow_zero (n : ℕ) : scalePow n 0 = 1 := by simp [scalePow]

theorem scalePow_population (hn : 1 ≤ n) : scalePow n 960 = n := by
  rw [scalePow,show 960 * (log (n:ℝ)/960) = log (n:ℝ) by ring,
    exp_log (by exact_mod_cast (show 0 < n by omega))]

theorem scalePow_reciprocal (hn : 1 ≤ n) : scalePow n (-960) = (n:ℝ)⁻¹ := by
  rw [← scalePow_inv,scalePow_population hn]

theorem scalePow_time (hn : 1 ≤ n) : scalePow n (-800) = (n:ℝ)^((-5:ℝ)/6) := by
  rw [scalePow,rpow_def_of_pos (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))]
  congr 1
  ring

theorem scalePow_mono (hn : 1 ≤ n) (hp : p ≤ q) : scalePow n p ≤ scalePow n q :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp
    (div_nonneg (log_nonneg (by exact_mod_cast hn)) (by norm_num)))

theorem scalePow_one (hn : 1 ≤ n) (hp : 0 ≤ p) : 1 ≤ scalePow n p :=
  (scalePow_zero _).symm.trans_le (scalePow_mono hn hp)

theorem scalePow_top (hp : 0 < p) : Tendsto (fun n => scalePow n p) atTop atTop :=
  tendsto_exp_atTop.comp (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (by norm_num : (0:ℝ) < 960)).const_mul_atTop hp)

theorem scalePow_eventually (hp : 0 < p) (C : ℝ) : ∀ᶠ n in atTop, C ≤ scalePow n p :=
  (scalePow_top hp).eventually (eventually_ge_atTop _)

theorem scalePow_ratio (hn : 1 ≤ n) : (n:ℝ) ≤ scalePow n 15 ^ 64 := by
  rw [scalePow_nat,show ((64:ℕ):ℝ)*15 = 960 by norm_num,scalePow_population hn]

end Tilt

end Matching

end FengWangKac.Boltzmann
