import FengWangKac.BoltzmannTiltSectorPrice
import FengWangKac.BoltzmannRootGap

/-! # Rényi comparison by a relative error and an integrable remainder -/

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

theorem relative_square (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ d)
    (he : |a-b| ≤ s*(a+b) + d) :
    (a-b)^2 ≤ (a+b)*(s^2*(a+b) + 2*d) := by
  have he' : |a-b| ≤ a+b := by
    rw [abs_le]
    constructor <;> linarith
  have h := mul_le_mul_of_nonneg_left he (abs_nonneg (a-b))
  rw [← sq, sq_abs] at h
  have ht := sq_nonneg (|a-b|-s*(a+b))
  rw [sub_sq,sq_abs] at ht
  linarith only [h,ht,mul_le_mul_of_nonneg_right he' hu]

theorem renyi_tangent (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (a * exp (r * log (a/b)) - a - r*(a-b)) * b ≤ (a-b)^2 := by
  have hp := weighted_power (div_pos ha hb).le hr hr'
  rw [rpow_def_of_pos (div_pos ha hb),mul_comm (log _)] at hp
  have he := mul_le_mul_of_nonneg_right hp (mul_pos ha hb).le
  rw [add_mul, mul_assoc r (a/b), ← mul_assoc (a/b),mul_comm (a/b) a,
    mul_assoc a,div_mul_cancel₀ _ hb.ne'] at he
  linarith only [he,mul_le_of_le_one_left (sq_nonneg (a-b)) hr']

theorem renyi_power_tail (ha : 0 < a) (hB : 0 < B) (hK : 1 ≤ K)
    (hk : B ≤ K^64) (hp : K ≤ exp (r * log (a/b))) :
    a * exp (r * log (a/b)) ≤ B⁻¹ * (a * exp ((65*r) * log (a/b))) := by
  let U := exp (r * log (a/b))
  have hu : 0 < U := exp_pos _
  have he : B ≤ U^64 := hk.trans (pow_le_pow_left₀ (zero_le_one.trans hK) hp 64)
  have hh : exp ((65*r) * log (a/b)) = U^65 := by
    rw [mul_assoc]
    simpa only [Nat.cast_ofNat,U] using Real.exp_nat_mul (r * log (a/b)) 65
  rw [hh,le_inv_mul_iff₀ hB]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
  change U^64 * (a*U) = a * U^65
  ring

theorem renyi_gap (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hB : 0 < B) (hK : 1 ≤ K) (hk : B ≤ K^64) (hu : 0 ≤ d)
    (he : |a-b| ≤ s*(a+b) + d) :
    a * exp (r * log (a/b)) - a - r*(a-b) ≤
      6*K * (s^2*(a+b) + 2*d) + B⁻¹ * (a * exp ((65*r) * log (a/b))) := by
  let E := s^2*(a+b)+2*d
  have hE : 0 ≤ E := by unfold E; positivity
  have hK' := zero_le_one.trans hK
  have hd := relative_square ha hb hu he
  rcases le_total a (2*b) with hx|hx
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    apply (mul_le_mul_iff_left₀ hb).mp
    refine (renyi_tangent ha hb hr hr').trans (hd.trans ?_)
    have hh : a+b ≤ 6*K*b := by linarith only [hx,hb,mul_le_mul_of_nonneg_right hK hb.le]
    exact (mul_le_mul_of_nonneg_right hh hE).trans_eq (by unfold E; ring)
  have hl : a * exp (r * log (a/b)) - a - r*(a-b) ≤ a * exp (r * log (a/b)) :=
    (sub_le_self _ (mul_nonneg hr (by linarith : 0 ≤ a-b))).trans (sub_le_self _ ha.le)
  rcases le_total (exp (r*log (a/b))) K with ht | ht
  · have he' : a ≤ 6 * E := by
      apply (mul_le_mul_iff_left₀ (add_pos ha hb)).mp
      unfold E
      linarith only [hd,mul_nonneg (by linarith : 0 ≤ a-2*b) (by linarith : 0 ≤ 5*a-3*b)]
    refine hl.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    exact (mul_le_mul he' ht (exp_pos _).le (by positivity)).trans_eq (by unfold E; ring)
  exact hl.trans (le_add_of_nonneg_of_le (by positivity) (renyi_power_tail ha hB hK hk ht))

end Tilt

end Matching

end FengWangKac.Boltzmann
