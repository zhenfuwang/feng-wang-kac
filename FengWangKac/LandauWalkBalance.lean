import FengWangKac.LandauWalkPullback

/-! # Cancellation for the average of two opposite signed steps -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}

/-- The norm cost of an antisymmetric perturbation of two vectors in the
same ball is quadratic in the perturbation. -/
theorem cancel (u v : Jet n) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (a : ℝ) :
    ‖u+v‖ + a * ‖u-v‖ ≤ (2+a^2)*M := by
  have hm := (norm_nonneg _).trans hu
  rcases hm.eq_or_lt with h|h
  · subst M
    rw [norm_le_zero_iff.mp hu,norm_le_zero_iff.mp hv]
    simp
  apply le_of_mul_le_mul_left _ h
  have hp := parallelogram_law_with_norm ℝ u v
  have hs := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have ht := pow_le_pow_left₀ (norm_nonneg _) hv 2
  nlinarith [sq_nonneg (‖u+v‖ - 2*M),sq_nonneg (‖u-v‖ - 2*a*M)]

theorem balanced (A B : Jet n →L[ℝ] Jet n) (u v : Jet n) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M)
    (ha : ‖A‖ ≤ C) (hb : ‖A-B‖ ≤ C * (2*|r|)) :
    ‖(u + r • A u) + (v + (-r) • B v)‖ ≤ (2 + (C^2+2*C)*r^2)*M := by
  have hc := (norm_nonneg _).trans ha
  have he : (u + r • A u) + (v + (-r) • B v) =
      (u+v) + r • (A (u-v) + (A-B) v) := by
    rw [map_sub,ContinuousLinearMap.sub_apply,smul_add,smul_sub,smul_sub,neg_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖u+v‖ + ‖r • (A (u-v) + (A-B) v)‖ := norm_add_le _ _
    _ ≤ ‖u+v‖ + |r| * (C * ‖u-v‖ + C * (2*|r|)*M) := by
      rw [norm_smul,Real.norm_eq_abs]
      refine add_le_add_left (mul_le_mul_of_nonneg_left ((norm_add_le (A (u-v)) ((A-B) v)).trans ?_)
        (abs_nonneg _)) _
      exact add_le_add ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
        (((A-B).le_opNorm _).trans (mul_le_mul hb hv (norm_nonneg _) (by positivity)))
    _ = ‖u+v‖ + (|r| * C) * ‖u-v‖ + 2*C*|r|^2*M := by ring
    _ ≤ (2+(|r| * C)^2)*M + 2*C*|r|^2*M := add_le_add_right (cancel u v hu hv _) _
    _ = _ := by rw [mul_pow,sq_abs]; ring

end Walk

end Landau

end FengWangKac
