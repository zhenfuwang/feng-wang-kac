import FengWangKac.BoltzmannTiltMotionPrice
import FengWangKac.BoltzmannTiltPairBudget

/-! # Simultaneous control of all costs at smoothing scale N to the minus one fifth -/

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

def blurScale (n : ℕ) := scalePow n (-192)

theorem blurScale_range (hn : 1 ≤ n) : blurScale n ∈ Ioc (0:ℝ) 1 :=
  ⟨scalePow_pos _ _,(scalePow_mono hn (by norm_num : (-192:ℝ) ≤ 0)).trans_eq (scalePow_zero n)⟩

theorem blurScale_inverse (n : ℕ) : PowerBound n (blurScale n)⁻¹ 192 := by
  rw [blurScale,scalePow_inv,neg_neg]
  exact power_self _ _

structure TrialCosts (n : ℕ) (K B C R : ℝ) : Prop where
  large : Large n
  slope : PowerBound n (K*R) 1
  cap : PowerBound n (entropyCap B R) 2
  price : PowerBound n (motionPrice (firstFactor (K*R)) (mixedFactor (K*R) C)) 2

theorem trial_costs (ha : 0 < a) (hk : 0 ≤ K) (hb : 1 ≤ B) (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, TrialCosts n K B C (logRadius a n) := by
  have hs := (Subpower.constant hk).mul (Subpower.radius ha)
  filter_upwards [eventually_large,hs 1 one_pos,Subpower.entropy_cap ha hb 2 two_pos,
    Subpower.motion_slope ha hk hc 2 two_pos] with n hn hh he hm
  exact ⟨hn,hh,he,hm⟩

namespace TrialCosts

variable (h : TrialCosts n K B C R)
include h

theorem close : K*R*blurScale n ≤ 1 :=
  ((h.slope.mul (power_self n (-192))).mono h.large (by norm_num : (1:ℝ)+ -192 ≤ 0)).le.trans_eq
    (scalePow_zero n)

theorem error : 2*(K*R)*blurScale n + blurScale n ≤ scalePow n (-185) := by
  have hh := (h.large.two.mul h.slope).mul (power_self n (-192))
  exact ((hh.sum (power_self n (-192)) h.large).mono h.large (by norm_num :
    1+max ((1:ℝ)+1+ -192) (-192) ≤ -185)).le

theorem motion (hc : 0 ≤ C) :
    PowerBound n (motionPrice (firstFactor (K*R)) (mixedFactor (K*R) C*(blurScale n)⁻¹)) 196 := by
  have hh := firstFactor_nonneg h.slope.nonneg
  have hv := mixedFactor_nonneg h.slope.nonneg hc
  have hd := blurScale_range h.large.one
  have hi := (h.price.mul (blurScale_inverse n)).mono h.large (by norm_num : (2:ℝ)+192 ≤ 196)
  exact hi.lower (motionPrice_nonneg hh (mul_nonneg hv (inv_nonneg.mpr hd.1.le)))
    (price_inverse hh hd _)

theorem distance (ha : 0 < a) (hr : a ≤ 2*a₀)
    (he : PowerBound n (capBudget C₀ a₀) 1) :
    PowerBound n (pairBudget C₀ a₀ (logRadius a n) (K*R) (blurScale n)) (-187) := by
  have hn := h.large
  have hh := (hn.two.mul h.slope).mul (power_self n (-192))
  have hu := logRadius_tail ha hn.one
  have ht : exp (-(a₀/2)*logRadius a n ^ 2) ≤ (n:ℝ)⁻¹ :=
    le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hr]) (sq_nonneg _))) hu
  have hv := he.mul (hn.reciprocal.lower (exp_pos _).le ht)
  exact (hn.two.mul (hh.sum hv hn)).mono hn (by norm_num)

end TrialCosts

end Tilt

end Matching

end FengWangKac.Boltzmann
