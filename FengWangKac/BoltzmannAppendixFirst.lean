import FengWangKac.BoltzmannAppendixInitialBudget

/-! # Weighted first derivatives for densities with locally Lipschitz logarithmic gradients -/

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

def firstPrice (C a L : ℝ) (j : ℕ) := (1+L)*(C*polynomialPrice a (j+1))

theorem tail_cancel (j m : ℕ) (v : Velocity) :
    tail (j+m) v * bracket v ^ m = tail j v := by
  have hp := (bracket_pos v).ne'
  unfold tail
  rw [pow_add]
  field_simp

theorem slice_c1 (h : LogSlice f c C a A L) : ContDiff ℝ 1 f := by
  have he : (fun v => exp (logDensity f v)) = f := funext fun v => exp_log (h.density.pos v)
  exact he ▸ (LongTime.log_c1 h.logControl).exp

theorem slice_decay (h : LogSlice f c C a A L) (j : ℕ) (v : Velocity) :
    f v ≤ C * polynomialPrice a j * tail j v := by
  rw [mul_assoc]
  exact (h.bounds.upper v).trans
    (mul_le_mul_of_nonneg_left (polynomial_bound h.bounds.decay j v) h.bounds.upper_pos.le)

theorem slice_first (h : LogSlice f c C a A L) (j : ℕ) :
    Jet j 1 f (firstPrice C a L j) := by
  have hi := contDiff_one_iff_fderiv.mp (slice_c1 h)
  have hp := h.bounds.upper_pos
  have hr := polynomialPrice_pos h.bounds.decay (j+1)
  have hl := h.logControl.nonneg
  rw [Jet,Jet]
  refine ⟨hi.1,fun v => ?_,hi.2,fun v => ?_⟩
  · rw [Real.norm_eq_abs,abs_of_pos (h.density.pos v)]
    exact (slice_decay h (j+1) v).trans (mul_le_mul
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hl))
      (tail_anti (Nat.le_succ _) v) (tail_pos _ _).le (by unfold firstPrice; positivity))
  rw [density_derivative h.density.pos h.logControl.diff,norm_smul,
    Real.norm_of_nonneg (h.density.pos v).le]
  refine (mul_le_mul (slice_decay h (j+1) v)
    ((h.logControl.first v).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (bracket_pos v).le)) (norm_nonneg _)
    ((h.density.pos v).le.trans (slice_decay h (j+1) v))).trans_eq ?_
  have he := tail_cancel j 1 v
  rw [pow_one] at he
  unfold firstPrice
  rw [← he]
  ring

theorem local_bracket (hx : ‖ξ‖ ≤ 1) (v : Velocity) : bracket (v+ξ) ≤ 2*bracket v := by
  have h := bracket_le_dist_add (v+ξ) v
  rw [add_sub_cancel_left] at h
  linarith [bracket_ge_one v]

theorem local_log (h : LogControl f L) (hx : ‖ξ‖ ≤ 1) (v : Velocity) :
    ‖inc ξ (fderiv ℝ (logDensity f)) v‖ ≤ L * (2*bracket v)^2 * ‖ξ‖ := by
  have hl := pow_le_pow_left₀ (bracket_pos _).le (local_bracket hx v) 2
  have hm := pow_le_pow_left₀ (bracket_pos v).le
    (show bracket v ≤ 2*bracket v by linarith [bracket_pos v]) 2
  rw [bracket_sq] at hl hm
  have he := h.variation _ ((linearEnergy_one v).trans hm) (v+ξ) hl v hm
  rw [add_sub_cancel_left] at he
  exact he

end Appendix

end FengWangKac.Boltzmann
