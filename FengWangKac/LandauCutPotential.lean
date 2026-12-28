import FengWangKac.LandauCutMajorant

/-! # One and two powers of decay for the convolved coefficient and its derivative -/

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

theorem potential_majorant (hg : Singular n K g) (hn : n ≤ 2) (hk : 0 ≤ K)
    (ha : 0 ≤ A) (hf : ∀ w, |f w| ≤ A*weight 3 w) (x : Velocity) :
    ∀ᵐ w ∂volume, bracket x^n * |g (x-w)*f w| ≤ (4*K*A)*envelope x w := by
  filter_upwards [ae_velocity_ne x] with w hw
  have hb := bracket_pos w
  have hd := norm_sub_pos_iff.mpr hw
  rw [abs_mul,← mul_assoc]
  calc
    _ ≤ 4*bracket w^2*K / min 1 (‖x-w‖^2) * (A*weight 3 w) :=
      mul_le_mul (kernel_shift hg hn hw) (hf w) (abs_nonneg _) (by positivity)
    _ = (4*K*A) * (weight 2 w / min 1 (‖x-w‖^2)) := by
      unfold weight
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (envelope_min x w hw) (by positivity)

theorem potential (hg : Singular n K g) (hn : n ≤ 2) (hk : 0 ≤ K)
    (ha : 0 ≤ A) (hf : ∀ w, |f w| ≤ A*weight 3 w) (x : Velocity) :
    bracket x^n * |convolve g f x| ≤ 4*K*A*cost := by
  have hb := bracket_pos x
  rw [convolve,← abs_of_pos (pow_pos hb n),← abs_mul,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((envelope_int x).const_mul (4*K*A)) ?_).trans_eq ?_
  · simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hb n)] using
      potential_majorant hg hn hk ha hf x
  rw [integral_const_mul,envelope_mass]

end Cut

end Landau

end FengWangKac
