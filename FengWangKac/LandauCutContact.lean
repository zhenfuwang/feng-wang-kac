import FengWangKac.LandauCutContactScale

/-! # The contact estimate independent of the smoothing radius and cutoff -/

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

def WeightedTrace (n : ℕ) (C : ℝ) := ∀ (S : DiffusionFrame) x,
  bracket x^2 * |frameLaplacian S (weight n) x| ≤ C*frameTrace S*weight n x

theorem tangent (he : 0 < ε) (hf : Data R B f) (hn : 2 ≤ n)
    (hc : WeightedTrace n C) (hC : 0 < C) (hM : 0 < M)
    (hh : ∀ w, f w ≤ M*weight n w) (hx : f x = M*weight n x) :
    contraction ε f f x ≤ C*(3*(4*B)*cost)*f x := by
  obtain ⟨S,hS⟩ := frame_exists he hf x
  have htr := hS.trace_scaled he hf.smooth.continuous (bracket_pos x)
    (scaled_at_contact hf hn hh hx)
  have hl : frameLaplacian S (weight n) x ≤ C*(3*(4*B)*cost)*weight n x := by
    have hb := bracket_pos x
    apply le_of_mul_le_mul_left _ (pow_pos hb 2)
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
      ((hc S x).trans ?_)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr hC.le)
      (weight_pos _ _).le).trans_eq (by ring)
  have ht (y) : f y - M*weight n y ≤ f x - M*weight n x := by
    rw [hx,sub_self]
    exact sub_nonpos.mpr (hh y)
  have hw := c2 (weight_smooth n)
  have ha := frameLaplacian_le_at_max (c2 hf.smooth) (contDiff_const.mul hw) ht S
  rw [laplacian_scale hw] at ha
  rw [hS.contract he hf (c2 hf.smooth),hx]
  exact ha.trans ((mul_le_mul_of_nonneg_left hl hM.le).trans_eq (by ring))

def exponent (B C : ℝ) := C*(3*(4*B)*cost) + 8*π*B + 1

theorem exponent_pos (hb : 0 < B) (hc : 0 < C) : 0 < exponent B C := by
  have := cost_nonneg
  unfold exponent
  positivity

theorem touch (he : 0 < ε) (hf : Data (2*R) B f) (hn : 2 ≤ n)
    (hc : WeightedTrace n C) (hC : 0 < C) (hM : 0 < M)
    (hh : ∀ w, f w ≤ M*weight n w) (hx : f x = M*weight n x) :
    rhs ε R f x < exponent B C * f x := by
  have hy := tangent he hf hn hc hC hM hh hx
  have hp : 0 < f x := by rw [hx];exact mul_pos hM (weight_pos _ _)
  have hb := (hf.range x).2
  have hB := hp.trans_le hb
  have hl : contraction ε f f x + 8*π*f x^2 ≤ (C*(3*(4*B)*cost) + 8*π*B)*f x := by
    rw [add_mul]
    exact add_le_add hy (by rw [mul_assoc (8*π) B,sq]
                            exact mul_le_mul_of_nonneg_left
                              (mul_le_mul_of_nonneg_right hb hp.le) (by positivity))
  have hu := bernsteinCutoff_range R x
  have := cost_nonneg
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans_lt ?_
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hu.1 hu.2)).trans_lt ?_
  exact mul_lt_mul_of_pos_right (lt_add_one _) hp

end Cut

end Landau

end FengWangKac
