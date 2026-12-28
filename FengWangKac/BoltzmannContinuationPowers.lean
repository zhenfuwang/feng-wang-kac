import FengWangKac.BoltzmannRelaxationProduction
import FengWangKac.BoltzmannFisherRegularRates

/-! # Bounds for reflected increments of every polynomial energy moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

def curvature (n : ℕ) := ((n:ℝ)+2)*((n:ℝ)+1)

theorem curvature_pos (n : ℕ) : 0 < curvature n := by unfold curvature; positivity

theorem cross (n : ℕ) (hx : x₀+d ∈ Icc 0 R) (hy : x₀-d ∈ Icc 0 R) :
    d * ((x₀+d)^(n+1) - (x₀-d)^(n+1)) ≤ 2*((n:ℝ)+1)*R^n*d^2 := by
  have hh : |(x₀+d)^(n+1) - (x₀-d)^(n+1)| ≤
      |(x₀+d)-(x₀-d)| * ((n+1:ℕ):ℝ) * max |x₀+d| |x₀-d| ^ (n+1-1) :=
    abs_pow_sub_pow_le _ _ _
  rw [abs_of_nonneg hx.1,abs_of_nonneg hy.1,show x₀+d-(x₀-d) = 2*d by ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at hh
  have he := pow_le_pow_left₀ (hx.1.trans (le_max_left _ _)) (max_le hx.2 hy.2) n
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left he (by positivity))) (abs_nonneg d)).trans_eq ?_
  calc
    _ = 2*((n:ℝ)+1)*R^n*|d|^2 := by ring
    _ = _ := by rw [sq_abs]

theorem reflected_power (n : ℕ) (hx : x₀+d ∈ Icc 0 R) (hy : x₀-d ∈ Icc 0 R) :
    (x₀+d)^(n+2) + (x₀-d)^(n+2) - 2*x₀^(n+2) ≤ curvature n * R^n * d^2 := by
  have hR := hx.1.trans hx.2
  have hp : 0 ≤ x₀ := by linarith only [hx.1,hy.1]
  have hu : x₀ ≤ R := by linarith only [hx.2,hy.2]
  induction n with
  | zero => unfold curvature; norm_num; linarith
  | succ n ih =>
    have hc := (mul_le_mul_of_nonneg_left ih hp).trans (mul_le_mul_of_nonneg_right hu
      (show 0 ≤ curvature n * R^n * d^2 by have := curvature_pos n; positivity))
    have hh := cross (n+1) hx hy
    rw [show n+1+2 = n+2+1 by omega,pow_succ (x₀+d) (n+2),pow_succ (x₀-d) (n+2),
      pow_succ x₀ (n+2)]
    simp only [curvature,Nat.cast_add,Nat.cast_one] at hc hh ⊢
    rw [pow_succ R] at hh ⊢
    linarith only [hc,hh]

end Continuation

end FengWangKac.Boltzmann
