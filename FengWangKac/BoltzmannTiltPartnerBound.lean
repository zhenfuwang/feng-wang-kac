import FengWangKac.BoltzmannTiltRoundedBounds

/-! # Gaussian envelopes for the normalized pair and its partner -/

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
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

def partnerEnvelope (C a : ℝ) :=
  4*exp 1*C^2 * ∫ y : Velocity, exp (-a*‖y‖^2)

theorem Rounded.gaussian (hw : Clock W B) (hf : LogSlice f c C a A L)
    (h : Rounded f (core (updated W B f) D R) Q K δ)
    (hd : K*δ ≤ 1) (hD : 1 ≤ D) (p : Pair) :
    pairDensity f Q p ≤ 4*exp 1*C^2 * pairBell a p := by
  have hp := updated_lower hw hf.density p
  have he := (h.upper p).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hd) (by norm_num))
    (core_le hD hp R) (core_pos _ _ _ _).le (by positivity))
  refine (mul_le_mul_of_nonneg_right he (product_pos hf.density p).le).trans ?_
  rw [mul_assoc]
  have hu := mul_le_mul_of_nonneg_left (update_gaussian hw hf p)
    (by positivity : 0 ≤ 2*exp 1)
  exact hu.trans_eq (by ring)

theorem Rounded.partner_bound (hw : Clock W B) (hf : LogSlice f c C a A L)
    (h : Rounded f (core (updated W B f) D R) Q K δ)
    (hd : K*δ ≤ 1) (hD : 1 ≤ D) (x : Velocity) :
    partner f Q x * f x ≤ bell (partnerEnvelope C a) a x := by
  let M := 4*exp 1*C^2
  have hi := (gaussian_integrable_velocity hf.bounds.decay).const_mul (M*exp (-a*‖x‖^2))
  rw [partner_eq hf.density]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ pairDensity f Q (x,y) from
      mul_nonneg (h.law.nonneg _) (product_pos hf.density _).le)]
    refine (h.gaussian hw hf hd hD (x,y)).trans_eq ?_
    rw [pairBell,energy,mul_add,exp_add,← mul_assoc]
  rw [integral_const_mul,partnerEnvelope,bell]
  unfold M
  ring

theorem normalized_pair_mass (h : Law f Q) :
    (∫ p, pairDensity f Q p) = 1 := (partner_mass h.density h.test).symm.trans h.mass

theorem pairDensity_nonneg (h : Law f Q) (p : Pair) : 0 ≤ pairDensity f Q p :=
  mul_nonneg (h.nonneg _) (product_pos h.density p).le

end Tilt

end Matching

end FengWangKac.Boltzmann
