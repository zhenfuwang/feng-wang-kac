import FengWangKac.BoltzmannHSUdProduct

/-! # Mixed terms with one or two differences on the partner density -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
theorem inc_mirror (hf : Second 8 f M) (hh : h ∈ Ioc 0 1)
    (hx : ‖x‖ ≤ h) (hγ : VerySoft γ) (hs : FoldAngle s) (X : Spin) (v : Velocity) :
    |inc x (mirror γ s X f) v| ≤ 72*M*min (s^2) h*spinWeight X := by
  have hM := hf.nonneg
  have hh₀ := hh.1
  rcases le_total (s^2) h with h₀|h₀
  · rw [min_eq_left h₀]
    exact (abs_sub _ _).trans ((add_le_add (mirror_bound hf hγ hs X (v+x))
      (mirror_bound hf hγ hs X v)).trans_eq (by ring))
  rw [min_eq_right h₀,mirror_inc]
  have hu (u) := (single hf hh.2 hx u).trans
    (mul_le_of_le_one_right (by positivity) (tail_one _ _))
  refine (mirror_uniform hu hγ hs X v).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (spinWeight_one X)
    (by positivity : 0 ≤ M*h),show 0 ≤ M*h by positivity]

theorem two_mirror (hf : Second 8 f M) (hh : h ∈ Ioc 0 1)
    (hx : ‖x‖ ≤ h) (hy : ‖y‖ ≤ h) (hγ : VerySoft γ) (hs : FoldAngle s)
    (X : Spin) (v : Velocity) :
    |inc x (inc y (mirror γ s X f)) v| ≤ 144*M*min (s^2) (h^2)*spinWeight X := by
  have hM := hf.nonneg
  have hh₀ := hh.1
  rcases le_total (s^2) (h^2) with h₀|h₀
  · have hu := inc_mirror hf hh hy hγ hs X
    have hi : s^2 ≤ h := h₀.trans (pow_le_of_le_one hh₀.le hh.2 (by decide))
    simp_rw [min_eq_left hi] at hu
    rw [min_eq_left h₀]
    exact (abs_sub _ _).trans ((add_le_add (hu (v+x)) (hu v)).trans_eq (by ring))
  rw [min_eq_right h₀,mirror_inc,mirror_inc]
  have hu (u) := (double hf hh.2 hx hy u).trans
    (mul_le_of_le_one_right (by positivity) (tail_one _ _))
  refine (mirror_uniform hu hγ hs X v).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (spinWeight_one X)
    (by positivity : 0 ≤ M*h^2),show 0 ≤ M*h^2 by positivity]

def crossCost (M h s : ℝ) := 144*M^2*h*min (s^2) (h^2)

theorem cross_first (hf : Second 8 f M) (m : Mesh x y z h)
    (hγ : VerySoft γ) (hs : FoldAngle s) (X : Spin) (v w : Velocity) :
    inc y (inc z (mirror γ s X f)) v * inc x f w ≤
      crossCost M h s * (spinWeight X*tail 8 w) := by
  have hM := hf.nonneg
  have hn := zero_le_one.trans (spinWeight_one X)
  have ha := two_mirror hf m.scale m.second m.third hγ hs X v
  have hb := single hf m.scale.2 m.first w
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)).trans_eq
    (by unfold crossCost; ring)

theorem cross_second (hf : Second 8 f M) (m : Mesh x y z h)
    (hγ : VerySoft γ) (hs : FoldAngle s) (X : Spin) (v w : Velocity) :
    inc x (mirror γ s X f) v * inc y (inc z f) w ≤
      crossCost M h s * (spinWeight X*tail 8 w) := by
  have hM := hf.nonneg
  have hn := zero_le_one.trans (spinWeight_one X)
  have ht := tail_pos 8 w
  have hh := m.scale.1
  have ha := inc_mirror hf m.scale m.first hγ hs X v
  have hb := double hf m.scale.2 m.second m.third w
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have hi : min (s^2) h*h ≤ min (s^2) (h^2) :=
    le_min ((mul_le_of_le_one_right (by positivity) m.scale.2).trans (min_le_left _ _))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le).trans_eq (sq _).symm)
  refine (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)).trans ?_
  unfold crossCost
  linarith only [mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ M^2*h*spinWeight X*tail 8 w),
    show 0 ≤ M^2*h*min (s^2) (h^2)*spinWeight X*tail 8 w by positivity]

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
