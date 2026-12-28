import FengWangKac.LandauCutSmoothing
import FengWangKac.LandauControlBounds
import FengWangKac.SmoothProfileEnvelope
import FengWangKac.SmoothProfileLimit

/-! # Polynomial envelopes for the initial Gaussian and its local translates -/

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

theorem weight_shift (n : ℕ) (h : ‖y-x‖ ≤ 1) :
    weight n y ≤ 2^(2*n) * weight n x := by
  have hx := bracket_pos x
  have hy := bracket_pos y
  have hb : bracket x ≤ 2*bracket y := by
    refine (bracket_le_dist_add x y).trans ?_
    rw [norm_sub_rev]
    linarith [bracket_ge_one y]
  rw [weight,weight,← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_eq_div,
    div_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ hx.le hb _

theorem gaussian_decay (hL : 0 < L) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : Velocity, L * exp (-‖x‖^2 / L) ≤ A * weight n x := by
  refine ⟨L*(L^n * n.factorial) * exp (1/L),by positivity,?_⟩
  intro x
  have hb := bracket_pos x
  have h := Real.pow_div_factorial_le_exp _
    (by positivity : 0 ≤ bracket x^2/L) n
  rw [div_pow,div_div] at h
  have h' : bracket x^(2*n) ≤ exp (bracket x^2/L) * (L^n*n.factorial) := by
    rw [pow_mul]
    exact (div_le_iff₀ (by positivity)).mp h
  rw [weight,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ L*exp (-‖x‖^2/L))).trans_eq ?_
  rw [show L*exp (-‖x‖^2/L)*(exp (bracket x^2/L)*(L^n*n.factorial)) =
      L*(L^n*n.factorial)*(exp (-‖x‖^2/L)*exp (bracket x^2/L)) by ring,← exp_add,bracket_sq]
  congr 2
  ring

theorem initial_curvature_weight (hf : Admissible a f) (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, bracket x^2 * f x ≤ A * weight m x := by
  obtain ⟨A,hA,h⟩ := gaussian_decay a.gaussian_pos (m+1)
  refine ⟨A,hA,fun x => ?_⟩
  have hb := bracket_pos x
  refine (mul_le_mul_of_nonneg_left ((hf.gaussian x).trans (h x)) (sq_nonneg _)).trans_eq ?_
  rw [weight_add,show weight 1 x = (bracket x^2)⁻¹ by rfl]
  field_simp

end Cut

end Landau

end FengWangKac
