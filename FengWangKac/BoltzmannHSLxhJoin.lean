import FengWangKac.BoltzmannHSLxhGame

/-! # The one-step dynamic programming inequality -/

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

def prepend (u : H) (t : ℝ) (a : ℝ → H) (x : ℝ) := if x ≤ t then u else a x

theorem Steps.join (ha : Steps a) (u : H) (t : ℝ) : Steps (Transport.prepend u t a) :=
  ha.prepend u t

variable [CompleteSpace E]

theorem Coordinates.before (A : Coordinates H E) (a : ℝ → H) (h : H)
    (hs : s ≤ u) (ht : u ≤ t) (z : E) :
    A.path (prepend h t a) s z u = z + (u-s) • A.drift h := by
  unfold path
  rw [← intervalIntegral.integral_const]
  congr 1
  refine intervalIntegral.integral_congr ?_
  intro r hr
  rw [uIcc_of_le hs] at hr
  simp [prepend,hr.2.trans ht]

theorem Coordinates.after (A : Coordinates H E) (ha : Steps a) (h : H)
    (hs : s ≤ t) (ht : t ≤ u) (z : E) :
    A.path (prepend h t a) s z u = A.path a t (z+(t-s) • A.drift h) u := by
  have hi := (ha.join h t).int A.drift
  change z + (∫ r in s..u, A.drift (prepend h t a r)) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi s t) (hi t u),← add_assoc]
  change A.path _ s z t + _ = _
  rw [A.before a h hs le_rfl z]
  unfold path
  congr 1
  refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
  rw [uIoc_of_le ht] at hr
  simp [prepend,not_le.mpr hr.1]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem Coordinates.cost_split (A : Coordinates H E) (ha : Steps a) (h : H)
    (hs : s ≤ t) (ht : t ≤ T) :
    (∫ x in s..T, A.cost (prepend h t a x)) =
      (t-s)*A.cost h + ∫ x in t..T, A.cost (a x) := by
  have hi := (ha.join h t).int A.cost
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi s t) (hi t T)]
  congr 1
  · rw [← smul_eq_mul,← intervalIntegral.integral_const]
    exact intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hs] at hx
      simp [prepend,hx.2]
  refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
  rw [uIoc_of_le ht] at hr
  simp [prepend,not_le.mpr hr.1]

theorem Coordinates.error_split (A : Coordinates H E) (ha : Steps a) (h : H)
    (hs : s ≤ t) (ht : t ≤ T) (z : E) :
    (∫ x in s..T, A.error (prepend h t a) s z x) ≤
      (t-s)*(‖z - A.obs h‖+(t-s)*‖A.drift h‖) +
      ∫ x in t..T, A.error a t (z+(t-s) • A.drift h) x := by
  have hi := A.error_int (ha.join h t) s z
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi s t) (hi t T)]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [← smul_eq_mul,← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on hs (hi s t) intervalIntegrable_const fun x hx => ?_
    refine (min_le_right _ _).trans ?_
    rw [A.before a h hx.1 hx.2 z,show prepend h t a x = h by simp [prepend,hx.2],
      add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hx.1)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub hx.2 le_rfl) (norm_nonneg _)
  refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
  rw [uIoc_of_le ht] at hr
  unfold error
  rw [A.after ha h hs hr.1.le z]
  simp [prepend,not_le.mpr hr.1]

variable [Nonempty H] (P : Game A)

theorem Game.join (h : H) (hs : s ≤ t) (ht : t ≤ P.T) (z : E) :
    P.value t (z+(t-s) • A.drift h) ≤
    P.value s z + (t-s)*(P.M * (‖z - A.obs h‖+(t-s)*‖A.drift h‖) + P.η * A.cost h) := by
  refine P.value_le _ _ fun a ha => ?_
  refine le_trans ?_ (add_le_add (P.le_value (hs.trans ht) z (ha.join h t)) (le_refl _))
  unfold pay
  rw [A.after ha h hs ht z,A.cost_split ha h hs ht]
  linarith [mul_le_mul_of_nonneg_left (A.error_split ha h hs ht z) P.fidelity]

theorem Game.shift (h : H) (hs : s ≤ t) (ht : t ≤ P.T) (y : E) :
    P.value t y ≤ P.value s (y - (t-s) • A.drift h) +
      (t-s)*(P.M * (‖y - A.obs h‖+2*(t-s)*‖A.drift h‖) + P.η * A.cost h) := by
  have he := P.join h hs ht (y - (t-s) • A.drift h)
  rw [sub_add_cancel] at he
  refine he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ?_ P.fidelity) le_rfl) (sub_nonneg.mpr hs)))
  rw [sub_right_comm]
  have hn := norm_sub_le (y - A.obs h) ((t-s) • A.drift h)
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs)] at hn
  linarith

end Transport
end FengWangKac.Boltzmann
