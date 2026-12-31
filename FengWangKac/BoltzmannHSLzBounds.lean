import FengWangKac.BoltzmannHSLzIntegral

/-! # Control of the tangential score by a constant vector -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem unit_cross (e : Direction) (v : Velocity) : ‖cross e v‖ ≤ ‖v‖ := by
  simpa using Fisher.cross_bound e v

theorem cross_approx (v w Z : Velocity) (he : e ∈ HSL.cap (d:Velocity) δ) :
    ‖cross d Z - cross e v‖ ≤ ‖v+w-Z‖ + δ * ‖v‖ + ‖w‖ := by
  have h₁ : ‖cross d (Z-(v+w))‖ ≤ ‖v+w-Z‖ := (unit_cross _ _).trans_eq (norm_sub_rev _ _)
  have h₂ : ‖cross ((d:Velocity)-e) v‖ ≤ δ * ‖v‖ := by
    refine (Fisher.cross_bound _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_sub_rev]; exact he
  have hh : cross d Z - cross e v =
      cross d (Z-(v+w)) + cross ((d:Velocity)-e) v + cross d w := by
    rw [map_sub,map_add,map_sub,LinearMap.sub_apply]
    abel
  rw [hh]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    (unit_cross _ _))

theorem cross_diff (v w Z : Velocity) (he : e ∈ HSL.cap (d:Velocity) δ) :
    ‖cross d Z - cross e (v-w)‖ ≤ ‖v+w-Z‖ + δ * ‖v‖ + 2 * ‖w‖ := by
  rw [map_sub,← sub_add]
  exact (norm_add_le _ _).trans ((add_le_add (cross_approx v w Z he)
    (unit_cross _ _)).trans_eq (by ring))

theorem transfer (X Y U : Velocity) {h E k t : ℝ} (hh : h ∈ Icc (0:ℝ) 1)
    (hY : ‖X-Y‖ ≤ E) (hU : ‖X-U‖ ≤ E) (ht : -(8*h*‖X‖*k) ≤ t) :
    h^2*‖Y‖^2 ≤ 4 * (h^2 * ⟪U,X⟫_ℝ + t) + 6 * E^2 + 256 * k^2 := by
  have h₀ : ‖Y‖ ≤ ‖X‖ + E := by
    have hp : ‖Y‖ ≤ ‖X-Y‖ + ‖X‖ := by simpa using norm_sub_le (X-Y) X
    linarith
  have h₁ : ‖Y‖^2 ≤ 2*‖X‖^2 + 2*E^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans (by linarith [sq_nonneg (‖X‖-E)])
  have h₂ := (le_abs_self _).trans ((abs_real_inner_le_norm (X-U) X).trans
    (mul_le_mul_of_nonneg_right hU (norm_nonneg _)))
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h₂
  have h₃ := mul_le_of_le_one_left (sq_nonneg E) (pow_le_one₀ hh.1 hh.2 (n := 2))
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg h),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg h),h₃,ht,
    sq_nonneg (h*‖X‖/2 - 8*k),sq_nonneg (h*(‖X‖/2-E))]

theorem triple_sq (x y z : ℝ) : (x+y+2*z)^2 ≤ 8*(x^2+y^2+z^2) := by
  linarith [sq_nonneg (x-y),sq_nonneg (x+y-2*z),sq_nonneg x,sq_nonneg y]

theorem tangential (v w Z : Velocity) (hd : 0 < δ) (hr : 0 < r)
    (he : e ∈ HSL.cap (d:Velocity) δ) :
    bump d δ e ^ 2 * ‖cross e v‖^2 ≤
      4 * (bump d δ e ^ 2 * ⟪cross e (v-w),cross d Z⟫_ℝ + (2/r)*slope (cross d Z) d δ e) +
      512 * (‖v+w-Z‖^2 + δ^2*‖v‖^2 + ‖w‖^2 + 1/(δ*r)^2) := by
  have hp := transfer (cross d Z) (cross e v) (cross e (v-w))
    (bump_mem _ _ _) ((cross_approx v w Z he).trans (by linarith [norm_nonneg w]))
    (cross_diff v w Z he) (slope_control (cross d Z) hd hr he)
  have hh := triple_sq ‖v+w-Z‖ (δ*‖v‖) ‖w‖
  rw [div_pow,one_pow] at hp
  linarith only [hp,hh,sq_nonneg ‖v+w-Z‖,sq_nonneg (δ*‖v‖),sq_nonneg ‖w‖,
    show 0 ≤ 1/(δ*r)^2 by positivity]

end Fisher.LocalCap
end FengWangKac.Boltzmann
