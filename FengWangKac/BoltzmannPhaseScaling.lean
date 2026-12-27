import FengWangKac.BoltzmannPhaseTaylor
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The diffusive Fourier scaling with a second-moment majorant -/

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
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

def phaseRemainder (x : ℝ) : ℂ := phase x - 1 + (x:ℂ)*Complex.I

theorem phaseRemainder_taylor (x : ℝ) :
    ‖phaseRemainder x - (-(↑(x^2) : ℂ)/2)‖ ≤ 4*|x|^3 := by
  rw [show phaseRemainder x - (-(↑(x^2) : ℂ)/2) = phase x - phasePolynomial x by
    unfold phaseRemainder phasePolynomial; ring]
  exact phase_taylor x

theorem phaseRemainder_bound (x : ℝ) : ‖phaseRemainder x‖ ≤ 5*x^2 := by
  by_cases h : |x| ≤ 1
  · have he := norm_le_norm_sub_add (phaseRemainder x) (-↑(x^2)/2)
    have hl := phaseRemainder_taylor x
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      Complex.norm_ofNat] at he
    rw [pow_succ |x| 2,sq_abs] at hl
    linarith only [he,hl,mul_le_of_le_one_right (sq_nonneg x) h,sq_nonneg x]
  have hx : 1 ≤ |x| := le_of_not_ge h
  have hx' : |x| ≤ x^2 := by nlinarith [sq_abs x]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [phase_norm,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
  linarith only [hx,hx']

def scaledPhase (n : ℕ) (x : ℝ) := (n:ℂ)*phaseRemainder (x/√(n:ℝ))

theorem scaledPhase_bound (n : ℕ) (x : ℝ) : ‖scaledPhase n x‖ ≤ 5*x^2 := by
  by_cases hn : n = 0
  · simp only [scaledPhase,hn,Nat.cast_zero,zero_mul,norm_zero]
    positivity
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [scaledPhase,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (phaseRemainder_bound _) hp.le).trans_eq ?_
  rw [div_pow,sq_sqrt hp.le]
  field_simp

theorem scaledPhase_limit (x : ℝ) :
    Tendsto (fun n => scaledPhase n x) atTop (𝓝 (-(↑(x^2):ℂ)/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (B^2))]
      with n hn
    exact (le_abs_self B).trans ((Real.sqrt_sq_eq_abs B).symm.trans_le (sqrt_le_sqrt hn))
  have hl : Tendsto (fun n : ℕ => 4*|x|^3 / √(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : -(↑(x^2):ℂ)/2 = (n:ℂ)*(-(↑((x/√(n:ℝ))^2):ℂ)/2) := by
    rw [div_pow,sq_sqrt hp.le,Complex.ofReal_div,Complex.ofReal_natCast]
    have hh : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [scaledPhase,he,← mul_sub,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (phaseRemainder_taylor _) hp.le).trans_eq ?_
  rw [abs_div,abs_of_pos (sqrt_pos.mpr hp),div_pow,pow_succ (√_) 2,sq_sqrt hp.le]
  field_simp

end FengWangKac.Boltzmann
