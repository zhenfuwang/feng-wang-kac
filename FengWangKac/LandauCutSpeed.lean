import FengWangKac.LandauCutFamilyLocal

/-! # Global speed bounds at the level of two initial derivatives -/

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

namespace Family
variable {F : Family a B T f} {times : ℕ → ℝ}

def speed (K C : ℝ) := 9*C*K + 8*π*K^2

theorem speed_pos (hk : 0 < K) (hc : 0 < C) : 0 < speed K C := by
  unfold speed
  positivity

theorem speed_bound (hf : Walk.Bounds 2 f K) (h : First ε f C) (hc : 0 < C)
    (R : ℝ) (x : Velocity) : |rhs ε R f x| ≤ speed K C := by
  have hk := hf.size
  have he (i j) : |bilinear ε f x (basis i) (basis j)| ≤ C :=
    le_trans (le_mul_of_one_le_left (abs_nonneg _) (bracket_ge_one x)) (h i j x).1
  have hl : |contraction ε f f x| ≤ 9*C*K := by
    have hj (i j) : |bilinear ε f x (basis i) (basis j) * partialD [i,j] f x| ≤ C*K := by
      rw [abs_mul]
      exact mul_le_mul (he i j) (hf _ le_rfl x) (abs_nonneg _) hc.le
    refine (uniform_sum (fun i => uniform_sum (hj i))).trans_eq ?_
    rw [Fintype.card_fin]
    push_cast
    ring
  obtain ⟨ha,hb⟩ := bernsteinCutoff_range R x
  rw [rhs,abs_mul,abs_of_nonneg (sq_nonneg _),speed]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha hb)).trans
    ((abs_add_le _ _).trans (add_le_add hl ?_))
  rw [abs_of_nonneg (by positivity : 0 ≤ 8*π*f x^2),← sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf [] (by simp) x) _)
    (by positivity)

theorem Uniform.bounds (h : Uniform F K L C) (ht : t ∈ Icc 0 (F.stop n)) :
    Walk.Bounds 2 (F.flow n t) K :=
  fun I hi x => (h.decay n t ht I hi x).trans
    (mul_le_of_le_one_right h.size.le (weight_one _ _))

theorem Uniform.time_bound (h : Uniform F K L C)
    (hs : s ∈ Icc 0 (F.stop n)) (ht : t ∈ Icc 0 (F.stop n)) (x : Velocity) :
    |F.flow n t x - F.flow n s x| ≤ speed K C * |t-s| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs (t-s)]
  refine (convex_Icc (0:ℝ) (F.stop n)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (F.solves n).equation r hr x) ?_ hs ht
  intro r hr
  rw [Real.norm_eq_abs]
  exact speed_bound (h.bounds hr) (h.first n r hr) h.first_pos _ _

end Family

end Cut

end Landau

end FengWangKac
