import FengWangKac.BoltzmannHSLxiMollify

/-! # Directional bounds for the smoothed dynamic value -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {m : Measure E} [m.IsAddHaarMeasure]

variable (q : Localizer m r) [Nonempty H] (P : Game A)

theorem Game.avg_lip (hs : s ∈ Icc 0 P.T) (y w : E) :
    q.avg (P.value s) y ≤ q.avg (P.value s) w + P.lip*‖y-w‖ := by
  apply q.compare (P.value_cont hs) (P.value_cont hs)
  intro z _
  simpa using P.value_lip hs (y-z) (w-z)

theorem Game.avg_close (hs : s ∈ Icc 0 P.T) (y : E) :
    |q.avg (P.value s) y - P.value s y| ≤ P.lip*r := by
  have hc : q.avg (fun _ => P.value s y) y = P.value s y := by
    rw [q.formula,integral_const_mul,q.unit,mul_one]
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ?_,sub_le_iff_le_add'.mpr ?_⟩
  · conv_rhs => lhs; rw [← hc]
    refine q.compare (P.value_cont hs) continuous_const _ _ fun z hz => ?_
    refine (P.value_lip hs _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      P.lip_nonneg))
    simpa using hz
  conv_lhs => rw [← hc]
  refine q.compare continuous_const (P.value_cont hs) _ _ fun z hz => ?_
  refine (P.value_lip hs _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    P.lip_nonneg))
  simpa using hz

theorem Game.avg_shift (h : H) (hs : s ∈ Icc 0 P.T) (ht : t ∈ Icc s P.T) (y : E) :
    q.avg (P.value t) y ≤ q.avg (P.value s) (y - (t-s) • A.drift h) +
      (t-s)*(P.M * (‖y - A.obs h‖+r+2*(t-s)*‖A.drift h‖) + P.η * A.cost h) := by
  refine q.compare (P.value_cont ⟨hs.1.trans ht.1,ht.2⟩) (P.value_cont hs) _ _ fun z hz => ?_
  refine (P.shift h ht.1 ht.2 _).trans ?_
  rw [sub_right_comm y z ((t-s) • A.drift h)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) P.fidelity) le_rfl)
    (sub_nonneg.mpr ht.1))
  rw [sub_right_comm]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hz)

theorem Game.avg_left (h : H) (hs : s ∈ Icc 0 P.T) (ht : t ∈ Icc s P.T) (y : E)
    (hy : ‖y‖ ≤ R) :
    q.avg (P.value t) y ≤ q.avg (P.value s) y +
      (t-s)*(P.lip*‖A.drift h‖ + P.M *
        (R + ‖A.obs h‖+r+2*P.T*‖A.drift h‖) + P.η * A.cost h) := by
  have hm : ‖y - A.obs h‖+r+2*(t-s)*‖A.drift h‖ ≤ R+‖A.obs h‖+r+2*P.T*‖A.drift h‖ := by
    exact add_le_add (add_le_add ((norm_sub_le _ _).trans (add_le_add hy le_rfl)) le_rfl)
      (mul_le_mul_of_nonneg_right (by linarith [hs.1,ht.2]) (norm_nonneg _))
  have hl := P.avg_lip q hs (y - (t-s) • A.drift h) y
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.1)] at hl
  linarith [P.avg_shift q h hs ht y,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm P.fidelity) (sub_nonneg.mpr ht.1)]

end Transport
end FengWangKac.Boltzmann
