import FengWangKac.BoltzmannAppendixFirst

/-! # Weighted second differences without classical second derivatives -/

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

def incrementPrice (C a L : ℝ) (j : ℕ) :=
  firstPrice C a L (j+1)*2^(j+1)*(1+2*L) + 4*L*(C*polynomialPrice a (j+2))

def secondPrice (C a L : ℝ) (j : ℕ) :=
  max (firstPrice C a L j) (incrementPrice C a L j * 2^j)

theorem slice_increments (h : LogSlice f c C a A L) (hx : ‖ξ‖ ≤ 1) (j : ℕ) :
    Jet j 1 (inc ξ f) (incrementPrice C a L j * ‖ξ‖) := by
  have hi := slice_first h (j+1)
  have hc : ContDiff ℝ 1 (inc ξ f) :=
    ((slice_c1 h).comp (contDiff_id.add contDiff_const)).sub (slice_c1 h)
  have hp := hi.nonneg
  have hl := h.logControl.nonneg
  have hh := h.bounds.upper_pos
  have hs := polynomialPrice_pos h.bounds.decay (j+2)
  have hb : firstPrice C a L (j+1)*2^(j+1) ≤ incrementPrice C a L j := by
    unfold incrementPrice
    exact (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  rw [Jet,Jet]
  refine ⟨hc.differentiable le_rfl,fun v => ?_,(contDiff_one_iff_fderiv.mp hc).2,fun v => ?_⟩
  · exact (hi.increment hx v).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (tail_anti (Nat.le_succ _) _)
      (tail_pos _ _).le (mul_nonneg (le_trans (by positivity) hb) (norm_nonneg _)))
  have he : fderiv ℝ (inc ξ f) v =
      inc ξ f v • fderiv ℝ (logDensity f) (v+ξ) +
      f v • inc ξ (fderiv ℝ (logDensity f)) v := by
    rw [inc_derivative ξ hi.smooth,density_derivative h.density.pos h.logControl.diff]
    simp only [inc,sub_smul,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (h.density.pos v).le]
  have h₁ := mul_le_mul (hi.increment hx v) ((h.logControl.first (v+ξ)).trans
    (mul_le_mul_of_nonneg_left (local_bracket hx v) hl)) (norm_nonneg _)
      ((norm_nonneg _).trans (hi.increment hx v))
  have h₂ := mul_le_mul (slice_decay h (j+2) v) (local_log h.logControl hx v)
    (norm_nonneg _) ((h.density.pos v).le.trans (slice_decay h (j+2) v))
  refine (add_le_add h₁ h₂).trans ?_
  have ht := tail_cancel j 1 v
  rw [pow_one] at ht
  have h₃ := congrArg (fun x => firstPrice C a L (j+1)*2^(j+1)*‖ξ‖*L*2*x) ht
  have h₄ := congrArg (fun x => C*polynomialPrice a (j+2)*L*4*‖ξ‖*x) (tail_cancel j 2 v)
  have ht₀ := (tail_pos j v).le
  unfold incrementPrice
  dsimp only at h₃ h₄
  linarith only [h₃,h₄,show 0 ≤ firstPrice C a L (j+1)*2^(j+1)*‖ξ‖*tail j v by positivity]

theorem slice_second (h : LogSlice f c C a A L) (j : ℕ) :
    Second j f (secondPrice C a L j) := by
  have hi := slice_first h j
  have hp (ξ : Velocity) (hx : ‖ξ‖ ≤ 1) := (slice_increments h hx j).nonneg
  refine ⟨h.continuous,fun v => ?_,fun {ξ} hx v => ?_,fun {ξ η} hx hy v => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hi.mono (le_max_left _ _)).value v
  · rw [← Real.norm_eq_abs]
    have hu := le_mul_of_one_le_right (hp ξ hx) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))
    rw [mul_right_comm] at hu
    rw [mul_right_comm]
    exact ((slice_increments h hx j).value v).trans (mul_le_mul_of_nonneg_right
      (hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (tail_pos _ _).le)
  rw [← Real.norm_eq_abs]
  refine ((slice_increments h hx j).increment hy v).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (tail_pos _ _).le)
      (norm_nonneg _)) (norm_nonneg _))
  exact le_of_eq (by ring)

end Appendix

end FengWangKac.Boltzmann
