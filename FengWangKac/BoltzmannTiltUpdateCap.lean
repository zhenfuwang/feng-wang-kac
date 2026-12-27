import FengWangKac.BoltzmannTiltUpdateMass

/-! # An energy bound on the unsmoothed likelihood independent of the collision law -/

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

def updateLog (c C A : ℝ) := 1+|log (2*C^2/c^2)|+A

theorem updateLog_one (c C : ℝ) (ha : 0 < A) : 1 ≤ updateLog c C A := by
  unfold updateLog
  linarith only [abs_nonneg (log (2*C^2/c^2)),ha]

theorem update_upper (hw : Clock W B) (hf : LogSlice f c C a A L) (p : Pair) :
    updated W B f p ≤ exp (updateLog c C A * pairSize p) := by
  have hu := update_gaussian hw hf p
  have hp : 0 ≤ updated W B f p :=
    (by norm_num : (0:ℝ) ≤ 1/2).trans (updated_lower hw hf.density p)
  have h₁ := (mul_le_mul_of_nonneg_left (hf.bounds.pair_lower p) hp).trans hu
  have he := energy_nonneg p
  have hc := hf.bounds.lower_pos
  have hC := hf.bounds.upper_pos
  have hd := hf.bounds.decay
  have h₂ : pairBell a p ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) he)
  have h₃ := h₁.trans (mul_le_of_le_one_right (by positivity) h₂)
  have h₄ : updated W B f p ≤ (2*C^2/c^2)*exp (A*energy p) := by
    rw [pairBell,neg_mul,exp_neg,← div_eq_mul_inv] at h₃
    have h₅ : updated W B f p * c^2 / exp (A*energy p) ≤ 2*C^2 := by
      rwa [mul_div_assoc]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (div_le_iff₀ (exp_pos _)).mp h₅
  have hj : 0 < 2*C^2/c^2 := by positivity
  refine h₄.trans ?_
  conv_lhs => lhs; rw [← exp_log hj]
  rw [← exp_add,exp_le_exp,updateLog,pairSize]
  have hh := abs_nonneg (log (2*C^2/c^2))
  linarith only [le_abs_self (log (2*C^2/c^2)),he,mul_nonneg hh he,hf.bounds.exponent]

theorem far_discount (hB : 1 ≤ B) (hR : 1 ≤ R) (hp : 2*R^2 ≤ energy p₀)
    (hu : q ≤ exp (B * pairSize p₀)) :
    q * exp (-(4*B)*max 0 (energy p₀ - R^2)) ≤ 1/2 := by
  have h₀ := one_le_pow₀ hR (n := 2)
  have h₁ : 1 ≤ 4*(energy p₀ - R^2)-pairSize p₀ := by
    unfold pairSize
    linarith only [hp,h₀]
  refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_
  rw [← exp_add,max_eq_right (by linarith only [hp,h₀] : 0 ≤ energy p₀ - R^2)]
  have h₂ := one_le_mul_of_one_le_of_one_le hB h₁
  refine le_trans (b := exp (-1)) (exp_le_exp.mpr (by linarith only [h₂])) ?_
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])

end Tilt

end Matching

end FengWangKac.Boltzmann
