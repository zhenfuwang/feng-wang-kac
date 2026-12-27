import FengWangKac.BoltzmannFourthTheorem

/-! # The logarithmic velocity radius and absorption of the energy tail -/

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
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

def logRadius (a : ℝ) (n : ℕ) := √((1+4/a)*(1+log (n:ℝ)))

theorem logFactor_one (hn : 1 ≤ n) : 1 ≤ 1+log (n:ℝ) :=
  le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hn))

theorem logRadius_sq (ha : 0 < a) (hn : 1 ≤ n) :
    logRadius a n ^ 2 = (1+4/a)*(1+log (n:ℝ)) :=
  sq_sqrt (mul_nonneg (by positivity) (zero_le_one.trans (logFactor_one hn)))

theorem logRadius_one (ha : 0 < a) (hn : 1 ≤ n) : 1 ≤ logRadius a n := by
  apply le_of_sq_le_sq _ (show 0 ≤ logRadius a n from sqrt_nonneg _)
  rw [logRadius_sq ha hn,one_pow]
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (logFactor_one hn)

theorem logRadius_power (ha : 0 < a) (hn : 1 ≤ n) :
    logRadius a n ^ 8 = (1+4/a)^4*(1+log (n:ℝ))^4 := by
  rw [show 8 = 2*4 by rfl,pow_mul,logRadius_sq ha hn,mul_pow]

theorem logRadius_tail (ha : 0 < a) (hn : 1 ≤ n) :
    exp (-(a/4)*logRadius a n ^ 2) ≤ (n:ℝ)⁻¹ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : -(a/4)*(1+4/a) = -(a/4)-1 := by field_simp; ring
  rw [logRadius_sq ha hn,← mul_assoc,he]
  refine le_trans (b := exp (-log (n:ℝ))) (exp_le_exp.mpr ?_) (by rw [exp_neg,exp_log hp])
  linarith only [mul_nonneg ha.le (zero_le_one.trans (logFactor_one hn))]

theorem LogSlice.large_logarithmic (hf : LogSlice f c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (hn : 2 ≤ n)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hp : LogProduction (largeCut b γ ε) F f k) :
    production (largeCut b γ ε) F f k ≤
      6 * fourthConstant b γ c C a A * entropyScale F f +
      256/(n:ℝ) * informationBound b γ L (logRadius a n) f := by
  have hx : 1 ≤ n := by omega
  have hr := logRadius_one hf.bounds.decay hx
  have hm := fourthConstant_nonneg b γ c C hf.bounds.decay hf.bounds.exponent
  have ht := logRadius_tail hf.bounds.decay hx
  have hs := hf.information_le hγ hb hr ε
  refine (hf.large_changes hγ hb hr hn he hF hp).trans ?_
  simp only [div_eq_mul_inv] at ht
  simp only [div_eq_mul_inv,entropyScale]
  have hu := mul_nonneg hm (inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n))
  linarith only [mul_le_mul_of_nonneg_left ht hm,hu,
    mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg n))]

end FengWangKac.Boltzmann
