import FengWangKac.BoltzmannHSUcStrip

/-! # An exponential comparison for a signed mixed quotient -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay Regularized

def lesser (Y : ℝ → Velocity → ℝ) (K B : ℝ) (t : ℝ) (v : Velocity) :=
  B - exp (-(K*t)) * |Y t v|

theorem lesser_joint (h : Joint u T) (K B : ℝ) : Joint (lesser u K B) T := by
  unfold Joint at h
  exact continuousOn_const.sub ((show ContinuousOn (fun x : ℝ × Velocity => exp (-(K*x.1)))
    (Icc 0 T ×ˢ (univ : Set Velocity)) by fun_prop).mul h.abs)

theorem lesser_far (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hi : ∀ t ∈ Icc 0 T, ∀ v, |u t v| ≤ M*tail 8 v) :
    FarNonnegative (lesser u K B) T := by
  apply far_of_tail hM
  intro r hr w
  have he : exp (-(K*r)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hK hr.1))
  unfold lesser
  linarith only [hB,(mul_le_of_le_one_left (abs_nonneg (u r w)) he).trans (hi r hr w)]

theorem lesser_max (hm : ∀ r ∈ Icc 0 T, ∀ w, lesser u K B t v ≤ lesser u K B r w)
    (ht : t ∈ Icc 0 T) (w : Velocity) : |u t w| ≤ |u t v| :=
  (mul_le_mul_iff_right₀ (exp_pos (-(K*t)))).mp ((sub_le_sub_iff_left B).mp (hm t ht w))

theorem lesser_derivative (ht : t ∈ Ioc 0 T) (hu : 0 ≤ u t v)
    (hm : ∀ r ∈ Icc 0 T, ∀ w, lesser u K B t v ≤ lesser u K B r w)
    (hd : HasDerivWithinAt (fun r => u r v) L (Icc 0 T) t) :
    K * u t v ≤ L := by
  have hl : HasDerivWithinAt (fun r => K*r) K (Icc 0 T) t := by
    simpa using ((hasDerivAt_id' t).const_mul K).hasDerivWithinAt (s := Icc 0 T)
  have hk : HasDerivWithinAt (fun r => B - exp (-(K*r))*u r v)
      (-(exp (-(K*t))*(-K*u t v + L))) (Icc 0 T) t := by
    convert (hl.neg.exp.mul hd).const_sub B using 1
    simp only [Pi.neg_apply]
    ring
  have hm' : ∀ r ∈ Icc 0 T, B - exp (-(K*t))*u t v ≤ B - exp (-(K*r))*u r v := by
    intro r hr
    have he := hm r hr v
    unfold lesser at he
    rw [abs_of_nonneg hu] at he
    exact he.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (le_abs_self _) (exp_pos _).le) B)
  have hh := derivative_at_minimum ht.1 ht.2 hk hm'
  by_contra! hf
  have hx := mul_neg_of_pos_of_neg (exp_pos (-(K*t)))
    (show -K*u t v + L < 0 by linarith only [hf])
  linarith only [hx,hh]

theorem lesser_above (ht : t ∈ Icc 0 T) (hK : 0 ≤ K)
    (hn : lesser u K B t v < 0) : B < |u t v| :=
  (sub_neg.mp hn).trans_le (mul_le_of_le_one_left (abs_nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hK ht.1))))

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
