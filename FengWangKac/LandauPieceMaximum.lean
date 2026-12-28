import FengWangKac.LandauPieceContact

/-! # Attainment of the weighted distance on a closed slab -/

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

theorem maximum (hc : ContinuousOn (Function.uncurry l) (Icc 0 s ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 s, ∀ v, l t v ≤ K*weight 2 v)
    (hi : ∀ v, l 0 v ≤ 0) (hs : 0 < s) (hv : 0 < l s v) :
    ∃ t ∈ Ioc 0 s, ∃ w, 0 < l t w ∧ ∀ r ∈ Icc 0 s, ∀ x, l r x ≤ l t w := by
  let R := max ‖v‖ (K/l s v)
  let A := Icc (0:ℝ) s ×ˢ closedBall (0:Velocity) R
  have hA : (s,v) ∈ A :=
    ⟨right_mem_Icc.mpr hs.le,by simpa only [mem_closedBall,dist_zero_right] using le_max_left ‖v‖ (K/l s v)⟩
  have ht : IsCompact A := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨⟨t,w⟩,hw,hm⟩ := ht.exists_isMaxOn ⟨_,hA⟩
    (hc.mono (prod_mono_right (subset_univ _)))
  have he : l s v ≤ l t w := @hm (s,v) hA
  have hp := hv.trans_le he
  have ht' : 0 < t := hw.1.1.lt_of_ne fun he' => by
    change 0 = t at he'
    subst t
    exact hp.not_ge (hi w)
  refine ⟨t,⟨ht',hw.1.2⟩,w,hp,?_⟩
  intro r hr x
  rcases le_total ‖x‖ R with hx|hx
  · exact @hm (r,x) ⟨hr,by simpa using hx⟩
  have hh : K/l s v ≤ bracket x^(2*2) :=
    ((le_max_right _ _).trans hx).trans ((norm_le_bracket x).trans
      (le_self_pow₀ (bracket_ge_one x) (by decide)))
  refine (hb r hr x).trans (le_trans ?_ he)
  rw [weight,← div_eq_mul_inv,div_le_iff₀ (pow_pos (bracket_pos _) _)]
  simpa only [mul_comm] using (div_le_iff₀ hv).mp hh

def distance (u b : ℝ → Velocity → ℝ) (d t : ℝ) (v : Velocity) :=
  exp (-d*t) * |u t v - b t v| / weight 2 v

theorem Piece.distance_cont (hu : Piece u T K) (hb : Piece b T K) (hs : s ≤ T) (d : ℝ) :
    ContinuousOn (Function.uncurry (distance u b d)) (Icc 0 s ×ˢ univ) := by
  refine ContinuousOn.mono (s := Icc 0 T ×ˢ univ) ?_ (prod_mono_left (Icc_subset_Icc_right hs))
  exact (((show Continuous (fun p : ℝ × Velocity => exp (-d*p.1)) by fun_prop).continuousOn).mul
    (hu.continuous.sub hb.continuous).abs).div
    ((weight_smooth 2).continuous.comp continuous_snd).continuousOn
    (fun _ _ => (weight_pos _ _).ne')

theorem Piece.distance_bound (hu : Piece u T K) (hb : Piece b T K) (hd : 0 ≤ d)
    (ht : t ∈ Icc 0 T) (v : Velocity) : distance u b d t v ≤ 2*K*weight 2 v := by
  have hx := hu.nonneg t ht v
  have hy := hb.nonneg t ht v
  have hi : |u t v - b t v| ≤ 2*K*weight 4 v :=
    abs_le.mpr ⟨by linarith [hb.upper t ht v,hu.upper t ht v],by linarith [hu.upper t ht v,hb.upper t ht v]⟩
  rw [distance,div_le_iff₀ (weight_pos _ _)]
  have hh := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) ht.1)
  exact ((mul_le_of_le_one_left (abs_nonneg _) hh).trans hi).trans_eq
    (by rw [mul_assoc (2*K),← weight_add])

end Landau

end FengWangKac
