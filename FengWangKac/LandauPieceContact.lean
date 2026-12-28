import FengWangKac.LandauPieceDifference

/-! # A strict comparison inequality at weighted contact -/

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

def WeightBound (C : ℝ) := ∀ S v, |frameLaplacian S (weight 2) v| ≤ C*frameTrace S*weight 2 v

theorem Piece.tangent (hu : Piece u T K) (hb : Piece b T K) (ht : t ∈ Ioo 0 T)
    (hc : WeightBound C) (hC : 0 < C) (hd : Bounded (u t - b t) M)
    (he : u t v - b t v = M*weight 2 v) :
    landauContraction (u t) (u t) v ≤ landauContraction (u t) (b t) v +
      M*(C*(3*K*cost)*weight 2 v) := by
  have hh := Ioo_subset_Icc_self ht
  have hi := hu.envelope hh
  have hq := hi.coefficient (hu.slice hh) v
  obtain ⟨S,hs,htr⟩ := hi.frame (hu.slice hh) (hu.nonneg t hh) v
  have hw : ContDiff ℝ (1+1) (weight 2) :=
    (weight_smooth 2).of_le (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top))
  have hM := hd.nonneg
  have hj : ∀ w, u t w - (b t w + M*weight 2 w) ≤ u t v - (b t v + M*weight 2 v) := by
    intro w
    have he' : u t w - b t w ≤ M*weight 2 w := (le_abs_self _).trans (hd w)
    linarith
  have ha := frameLaplacian_le_at_max (hu.twice ht)
    ((hb.twice ht).add (contDiff_const.mul hw)) hj S
  rw [hq.contraction_eq (hu.twice ht) hs,hq.contraction_eq (hb.twice ht) hs]
  rw [laplacian_add (hb.twice ht) (contDiff_const.mul hw),laplacian_scale hw] at ha
  exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (((le_abs_self _).trans (hc S v)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htr hC.le) (weight_pos _ _).le)) hM))

def rate (C K : ℝ) := C*(3*K*cost) + 9*cost*K + 16*π*K + 1

theorem rate_pos (hC : 0 < C) (hK : 0 < K) : 0 < rate C K := by
  have := cost_nonneg
  unfold rate
  positivity

theorem Piece.contact (hu : Piece u T K) (hb : Piece b T K) (ht : t ∈ Ioo 0 T)
    (hc : WeightBound C) (hC : 0 < C) (hd : Bounded (u t - b t) M)
    (hM : 0 < M) (he : u t v - b t v = M*weight 2 v) :
    operator (u t) v - operator (b t) v < rate C K * (M*weight 2 v) := by
  have hi := hu.tangent hb ht hc hC hd he
  have hj := hu.error hb ht hd v
  have hk := hu.reaction hb (Ioo_subset_Icc_self ht) hd v
  unfold operator rate
  linarith only [hi,hj,hk,mul_pos hM (weight_pos 2 v)]

end Landau

end FengWangKac
