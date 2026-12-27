import FengWangKac.BoltzmannTiltPartnerBound

/-! # An integrated absolute error for replacing the clock update -/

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

def capTail (C a R : ℝ) (p : Pair) := 2*C^2 * exp (-(a/2)*R^2) * pairBell (a/2) p

def capBudget (C a : ℝ) := 2*C^2 * ∫ p, pairBell (a/2) p

theorem capTail_int (C R : ℝ) (ha : 0 < a) : Integrable (capTail C a R) :=
  (pairBell_integrable (half_pos ha)).const_mul _

theorem capTail_mass (C a R : ℝ) :
    (∫ p, capTail C a R p) = capBudget C a * exp (-(a/2)*R^2) := by
  unfold capTail capBudget
  rw [integral_const_mul]
  ring

theorem Rounded.deficit (hw : Clock W B) (hf : LogSlice f c C a A L)
    (h : Rounded f (core (updated W B f) D R) Q K δ)
    (hd : 0 ≤ δ) (p : Pair) :
    pairDensity f (updated W B f) p - pairDensity f Q p ≤
      2*K*δ*pairDensity f (updated W B f) p + capTail C a R p := by
  have hm := h.spatial.slope
  have hi := updated_lower hw hf.density p
  have hp := (by norm_num : (0:ℝ) ≤ 1/2).trans hi
  have hu := product_pos hf.density p
  have ha := hf.bounds.decay
  rcases le_total (energy p) (R^2) with he|he
  · have hh := h.lower p
    rw [core_inside hi he,← div_le_iff₀' (exp_pos _),div_eq_mul_inv,← exp_neg] at hh
    have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (-(2*K*δ))) hp
    have hg : updated W B f p - Q p ≤ 2*K*δ * updated W B f p := by
      linarith only [hh,ht]
    refine le_add_of_le_of_nonneg ?_ ?_
    · rw [pairDensity,pairDensity,← sub_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hg hu.le
    unfold capTail pairBell
    positivity
  have ht := (update_gaussian hw hf p).trans (show 2*C^2 * pairBell a p ≤ capTail C a R p by
    unfold capTail pairBell
    rw [mul_assoc (2*C^2),← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left he ha.le])) (by positivity))
  refine (sub_le_self _ (pairDensity_nonneg h.law p)).trans ?_
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (mul_nonneg hp hu.le)) ht

end Tilt

end Matching

end FengWangKac.Boltzmann
