import FengWangKac.BoltzmannAppendixApproximation

/-! # Polynomial decay after division by a wider Gaussian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

def profile (s : ℝ) (f : Velocity → ℝ) (v : Velocity) := exp (s*‖v‖^2) * f v

def polynomialPrice (a : ℝ) (k : ℕ) := (((k:ℝ)+1)/a)^k * exp a

theorem polynomialPrice_pos (ha : 0 < a) (k : ℕ) : 0 < polynomialPrice a k := by
  unfold polynomialPrice
  positivity

theorem polynomial_bound (ha : 0 < a) (k : ℕ) (v : Velocity) :
    exp (-a*‖v‖^2) ≤ polynomialPrice a k * tail k v := by
  let R := ((k:ℝ)+1)/a
  have hr : 0 < R := by unfold R; positivity
  have hb : bracket v ≤ R * exp (bracket v^2 / R) := by
    have h₁ : bracket v ≤ bracket v ^ 2 := by nlinarith [bracket_ge_one v]
    exact h₁.trans ((div_le_iff₀' hr).mp (by linarith only [add_one_le_exp (bracket v ^ 2 / R)]))
  have hk : bracket v^k ≤ R^k * exp (a*bracket v^2) := by
    refine (pow_le_pow_left₀ (bracket_pos v).le hb k).trans ?_
    rw [mul_pow,← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg hr.le _)
    rw [← mul_div_assoc,div_le_iff₀ hr]
    unfold R
    field_simp
    linarith only [sq_nonneg (bracket v)]
  rw [tail,← div_eq_mul_inv,le_div_iff₀ (pow_pos (bracket_pos v) _)]
  refine (mul_le_mul_of_nonneg_left hk (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,bracket_sq,
    show -a*‖v‖^2 + a*(1+‖v‖^2) = a by ring]
  rfl

theorem profile_upper (hf : f v ≤ bell C a v) (s : ℝ) :
    profile s f v ≤ bell C (a-s) v := by
  unfold profile
  refine (mul_le_mul_of_nonneg_left hf (exp_pos _).le).trans_eq ?_
  rw [bell,bell,mul_left_comm,← Real.exp_add]
  congr 2
  ring

theorem profile_decay (hf : Datum f C a L) (hs : s ≤ a-d) (hd : 0 < d) (k : ℕ) (v : Velocity) :
    profile s f v ≤ C * polynomialPrice d k * tail k v := by
  rw [mul_assoc]
  exact (profile_upper (hf.upper v) s).trans
    ((bell_mono hf.amplitude.le le_rfl (by linarith : d ≤ a-s) v).trans
      (mul_le_mul_of_nonneg_left (polynomial_bound hd k v) hf.amplitude.le))

theorem profile_mix (f g : Velocity → ℝ) (s δ : ℝ) :
    profile s (mix δ f g) = mix δ (profile s f) (profile s g) := by
  funext v
  unfold profile mix
  ring

theorem profile_tail (s : ℝ) :
    profile s (tailDensity s) = fun v => tailScale s * tail 8 v := by
  funext v
  rw [profile,tailDensity,tail_formula,mul_left_comm,← mul_assoc (exp _),← exp_add,
    neg_mul,add_neg_cancel,exp_zero,one_mul]

theorem profile_equation (s : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    exp (-s*‖v‖^2)*profile s f v = f v := by
  rw [profile,← mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_mul]

theorem profile_continuous (s : ℝ) (hf : Continuous f) : Continuous (profile s f) := by
  unfold profile
  fun_prop

end Appendix

end FengWangKac.Boltzmann
