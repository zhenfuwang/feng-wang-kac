import FengWangKac.LandauCutLocalize

/-! # Only a zeroth-order tail enters the distant part of the convolution -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem far_bound (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hf : Bounded f A)
    (hk : 0 < K) (hg : ∀ z, 1 ≤ ‖z‖ → |g z| ≤ K) :
    |convolve g (outside r f) x| ≤ K*A*cost := by
  have ha := hf.nonneg
  rw [convolve,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((envelope_int x).const_mul (K*A)) ?_).trans_eq ?_
  · filter_upwards with w
    rw [Real.norm_eq_abs,abs_mul]
    have he := envelope_nonneg x w
    by_cases h : outside r f w = 0
    · rw [h,abs_zero,mul_zero]
      positivity
    have hw : weight 2 w ≤ envelope x w :=
      le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by positivity) _)
    rw [mul_assoc]
    exact mul_le_mul (hg _ (separated hr hx h)) ((outside_le _ _ _).trans ((hf w).trans
      (mul_le_mul_of_nonneg_left hw ha))) (abs_nonneg _) hk.le
  rw [integral_const_mul,envelope_mass]

theorem far_uniform (ha : 0 < A) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > (0:ℝ), ∀ i j, ∀ I : Word, I.length ≤ n →
      ∀ ⦃f x r⦄, Bounded f A → 1 ≤ r → ‖x‖ ≤ r →
      |convolve (partialD I (kernel ε (basis i) (basis j))) (outside r f) x| ≤ K := by
  obtain ⟨C,hC,hc⟩ := kernel_far n
  have := cost_nonneg
  refine ⟨C*A*cost+1,by positivity,?_⟩
  intro ε he i j I hi f x r hf hr hx
  exact (far_bound hr hx hf hC (hc ε he i j I hi)).trans (le_add_of_nonneg_right zero_le_one)

end Cut

end Landau

end FengWangKac
