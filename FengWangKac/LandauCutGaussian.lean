import FengWangKac.LandauCutDecay
import FengWangKac.BarrierGaussian

/-! # A strict Gaussian subsolution from an upper trace bound -/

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

def TraceBound (ε : ℝ) (u : ℝ → Velocity → ℝ) (τ L : ℝ) :=
  ∀ t ∈ Icc 0 τ, ∀ x S, Frame ε (u t) x S → frameTrace S ≤ L

def dampingRate (A L : ℝ) := 2*A*L + 1

theorem slow_contact (he : 0 < ε) (hf : Data (2*R) B f) (hS : Frame ε f x S)
    (hL : 0 < L) (hs : frameTrace S ≤ L) (hd : 0 < d) (hA : 0 < A)
    (hm : ∀ y, gaussianBarrier d A (dampingRate A L) t y - f y ≤
      gaussianBarrier d A (dampingRate A L) t x - f x) :
    gaussianBarrier d A (dampingRate A L) t x * (-dampingRate A L) < rhs ε R f x := by
  let k := dampingRate A L
  let g := gaussianBarrier d A k t
  have hp : 0 < g x := gaussianBarrier_pos hd _ _ _ _
  have hg : ContDiff ℝ (1+1) g :=
    contDiff_const.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).exp
  have hl := frameLaplacian_le_at_max hg (c2 hf.smooth) hm S
  rw [show g = gaussianBarrier d A k t from rfl,frameLaplacian_gaussianBarrier] at hl
  have ht : g x * (-(2*A*L)) ≤ frameLaplacian S f x := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hp.le) hl
    have hq := mul_nonneg (show 0 ≤ 4*A^2 by positivity) (frameQuadratic_nonneg S x)
    linarith only [hq,mul_le_mul_of_nonneg_left hs hA.le]
  have hh : (bernsteinCutoff R x)^2 ≤ 1 :=
    pow_le_one₀ (bernsteinCutoff_range _ _).1 (bernsteinCutoff_range _ _).2
  rw [hS.rhs_eq he hf]
  calc
    g x * (-k) < g x * (-(2*A*L)) := mul_lt_mul_of_pos_left (by unfold k dampingRate;linarith) hp
    _ ≤ bernsteinCutoff R x^2 * (g x * (-(2*A*L))) :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonpos_right hh
        (mul_nonpos_of_nonneg_of_nonpos hp.le (neg_nonpos.mpr (by positivity))))
    _ ≤ _ := mul_le_mul_of_nonneg_left (ht.trans (le_add_of_nonneg_right (by positivity)))
      (sq_nonneg _)

end Cut

end Landau

end FengWangKac
