import FengWangKac.LandauPieceWeight

/-! # The error when freezing the diffusion matrix at another solution -/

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

theorem Piece.weaken (hu : Piece u T K) (hs : 0 < s) (hsT : s ≤ T) (hK : K ≤ L) :
    Piece u s L := by
  have hi : Ioo 0 s ⊆ Ioo 0 T := fun _ ht => ⟨ht.1,ht.2.trans_le hsT⟩
  have hj := Icc_subset_Icc_right (a := (0:ℝ)) hsT
  refine ⟨hs,hu.size.trans_le hK,fun t ht => hu.nonneg _ (hj ht),
    hu.continuous.mono (prod_mono_left hj),hu.smooth.mono (prod_mono_left hi),
    fun t ht => hu.equation _ (hi ht),fun t ht v => ?_,fun t ht i j v => ?_⟩
  · exact (hu.upper _ (hj ht) v).trans (mul_le_mul_of_nonneg_right hK (weight_pos _ _).le)
  exact (hu.second _ (hi ht) i j v).trans (mul_le_mul_of_nonneg_right hK (weight_pos _ _).le)

theorem Piece.twice (hu : Piece u T K) (ht : t ∈ Ioo 0 T) : ContDiff ℝ (1+1) (u t) :=
  (hu.space ht).of_le (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top))

theorem Piece.error (hu : Piece u T K) (hb : Piece b T K) (ht : t ∈ Ioo 0 T)
    (hd : Bounded (u t - b t) M) (v : Velocity) :
    landauContraction (u t) (b t) v - landauContraction (b t) (b t) v ≤
      9 * (M*cost*(K*weight 2 v)) := by
  have hh := Ioo_subset_Icc_self ht
  unfold landauContraction
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, M*cost*(K*weight 2 v) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (matrix_difference (hu.envelope hh) (hb.envelope hh) (hu.slice hh)
        (hb.slice hh) hd v i j) (hb.second _ ht i j v) (abs_nonneg _)
        (mul_nonneg hd.nonneg cost_nonneg)
    _ = _ := by simp; ring

theorem Piece.reaction (hu : Piece u T K) (hb : Piece b T K) (ht : t ∈ Icc 0 T)
    (hd : Bounded (u t - b t) M) (v : Velocity) :
    8*π*u t v^2 - 8*π*b t v^2 ≤ 16*π*K*(M*weight 2 v) := by
  have hi : u t v + b t v ≤ 2*K := by
    linarith only [(le_abs_self _).trans ((hu.envelope ht).cap v),
      (le_abs_self _).trans ((hb.envelope ht).cap v)]
  have hh : u t v - b t v ≤ M * weight 2 v := (le_abs_self _).trans (hd v)
  have he := mul_le_mul hh hi (add_nonneg (hu.nonneg t ht v) (hb.nonneg t ht v))
    (mul_nonneg hd.nonneg (weight_pos _ _).le)
  linarith only [mul_le_mul_of_nonneg_left he pi_pos.le]

end Landau

end FengWangKac
