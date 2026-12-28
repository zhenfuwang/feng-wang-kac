import FengWangKac.OriginalPaperTopology
import FengWangKac.PolynomialRadial
import FengWangKac.HigherBernsteinBasic
import FengWangKac.HigherCutoff

/-! # The classical Coulomb equation before a stopping time -/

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

/-- Polynomial spatial decay allows comparison and passage to the initial time.
The exponent is twice the index. -/
def weight (n : ℕ) (x : Velocity) := (bracket x ^ (2*n))⁻¹

theorem weight_pos (n : ℕ) (x : Velocity) : 0 < weight n x :=
  inv_pos.mpr (pow_pos (bracket_pos x) _)

theorem weight_one (n : ℕ) (x : Velocity) : weight n x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one x))

theorem weight_anti (h : n ≤ N) (v : Velocity) : weight N v ≤ weight n v :=
  (inv_le_inv₀ (pow_pos (bracket_pos v) _) (pow_pos (bracket_pos v) _)).mpr
    (pow_le_pow_right₀ (bracket_ge_one v) (by omega))

theorem weight_smooth (n : ℕ) : ContDiff ℝ ∞ (weight n) := by
  have he : weight n = weightedCutoff n 1 := by ext x; simp [weight,weightedCutoff]
  rw [he]
  exact weightedCutoff_smooth n contDiff_const

theorem weight_int (hn : 2 ≤ n) : Integrable (weight n) :=
  integrable_bracket_inv_four.mono' (weight_smooth n).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (weight_pos n x).le).trans_le (weight_anti hn x))

theorem weight_add (n N : ℕ) (x : Velocity) : weight (n+N) x = weight n x * weight N x := by
  rw [weight,mul_add,pow_add,mul_inv,weight,weight]

def operator (f : Velocity → ℝ) (x : Velocity) :=
  landauContraction f f x + 8*π*f x^2

/-- Only interior times require the pointwise equation and smoothness.
The size constant may depend on the piece. -/
structure Piece (u : ℝ → Velocity → ℝ) (T K : ℝ) : Prop where
  time : 0 < T
  size : 0 < K
  nonneg : ∀ t ∈ Icc 0 T, ∀ v, 0 ≤ u t v
  continuous : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ)
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioo 0 T ×ˢ univ)
  equation : ∀ t ∈ Ioo 0 T, ∀ v, HasDerivAt (fun r => u r v) (operator (u t) v) t
  upper : ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ K * weight 4 v
  second : ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, ∀ v,
    |D (basis i) (D (basis j) (u t)) v| ≤ K * weight 2 v

theorem Piece.slice (hu : Piece u T K) (ht : t ∈ Icc 0 T) : Continuous (u t) :=
  hu.continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,mem_univ _⟩)

theorem Piece.space (hu : Piece u T K) (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (u t) :=
  hu.smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,mem_univ _⟩)

theorem Piece.bound (hu : Piece u T K) (ht : t ∈ Icc 0 T) (v : Velocity) :
    |u t v| ≤ K * weight 2 v := by
  rw [abs_of_nonneg (hu.nonneg t ht v)]
  exact (hu.upper t ht v).trans (mul_le_mul_of_nonneg_left (weight_anti (by decide : 2 ≤ 4) v) hu.size.le)

end Landau

end FengWangKac
