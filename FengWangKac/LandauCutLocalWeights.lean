import FengWangKac.LandauCutLocalEnergy

/-! # Localizers from arbitrary weighted Bernstein cutoffs -/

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

theorem weighted_value (n : ℕ) (ψ : Velocity → ℝ) (x : Velocity) :
    weightedCutoff n ψ x = ψ x * weight n x := by
  rw [weightedCutoff,weight,div_eq_mul_inv]

theorem localizer (h : Cutoff.Bounds n M ψ) (hm : 0 < M)
    (hs : frameTrace S ≤ L) (hx : 0 < ψ x) :
    Localizer (M*L) (weight n x) S (weightedCutoff n ψ) x := by
  have hw := weight_pos n x
  have hb := bracket_pos x
  refine ⟨weightedCutoff_pos _ hx,?_,?_,?_⟩
  · rw [weighted_value]
    exact mul_le_of_le_one_left hw.le (h.range x).2
  · have h₁ : |bracket x^(2*n) * bracket x^2 * frameLaplacian S (weightedCutoff n ψ) x| ≤
        M * frameTrace S := by
      unfold frameLaplacian frameTrace
      rw [Finset.mul_sum,Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        h.hessian x hx (S i))
    rw [abs_mul,abs_of_pos (by positivity : 0 < bracket x^(2*n)*bracket x^2)] at h₁
    rw [weight,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (bracket_ge_one x))) (abs_nonneg _))
      (h₁.trans (mul_le_mul_of_nonneg_left hs hm.le))
  · let p := gradient (weightedCutoff n ψ) x
    have h₁ : (bracket x^(2*n) * bracket x)^2 * frameQuadratic S p ≤ M * ψ x * frameTrace S := by
      unfold frameQuadratic frameTrace
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact h.square x hx (S i)
    rw [weighted_value,show M*L*weight n x * (ψ x*weight n x) =
      M*ψ x*L*(weight n x)^2 by ring,weight,inv_pow,← div_eq_mul_inv,
      le_div_iff₀ (by positivity),mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (frameQuadratic_nonneg _ _))
      (h₁.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
    exact pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (bracket_ge_one _)) _

end Cut

end Landau

end FengWangKac
