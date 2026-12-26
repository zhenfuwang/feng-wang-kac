import FengWangKac.SharpFirstFlow
import FengWangKac.SharpTailPath

/-!
# Uniform domination for the smoothed reference flow

The physical flux is the smoothing of the original mass flux. Rewriting
it after the weak chain rule will recover the commutation error.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp.First

variable {l L G H h : ℝ} {u : ℝ → Velocity → ℝ}

def refFlux (h : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  smooth h (landauMassFlux (u t))

theorem refFlux_eq (d : Reference l L G H u) (hh : 0 < h) (hh' : h ≤ 1)
    {t : ℝ} (ht : 0 < t) (v : Velocity) :
    refFlux h u t v = smooth h (u t) v •
      (meanFlux (smooth h (u t)) v + fluxError h (u t) v) := by
  rw [smul_add,(d.slice t ht).flux_error_eq hh hh']
  exact (add_sub_cancel _ _).symm

theorem smoothed_flow (d : Reference l L G H u)
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0)) (hh : 0 < h) (hh' : h ≤ 1) :
    Flow (fun t => smooth h (u t)) (refFlux h u) := by
  let ρ (t : ℝ) := smooth h (u t)
  have w := d.smoothed hh hh'
  refine ⟨fun _ hu => (w _ hu).diff.continuous,d.smooth_continuous_time ht h,?_,?_,?_⟩
  · intro t hs
    exact (smooth_contDiff (d.slice t hs).massFlux.continuous hh).of_le (by simp)
  · intro t hs v
    rw [refFlux,divergence_smooth (d.slice t hs).massFlux hh]
    exact smooth_density_time d.lower d.upper (fun s hs => d.profile s hs.le) d.space
      (fun s hs => d.flux s hs.le) d.equation hh hh' hs v
  let M := (3*G+5*H) * (L * exp (l/3)/(l/3)) * fluxEnvelopeMass (2*(l/3))
  let C := 1 + |M| + 2 * linearScale l L G H
  let a := lowerScale l L / 3
  let K := upperScale l L * exp a / a
  let b (v : Velocity) := K * exp (-(2*a) * ‖v‖^2)
  have ha : 0 < a := div_pos (w 0 le_rfl).lower (by norm_num)
  have hC := linearScale_nonneg l L G H
  have h₁ : 1 ≤ C := by unfold C; linarith [abs_nonneg M]
  have h₂ : |M| ≤ C := by unfold C; linarith
  have h₃ : 2 * linearScale l L G H ≤ C := by unfold C; linarith [abs_nonneg M]
  have hρ (t) (hu : 0 ≤ t) (v : Velocity) : ρ t v * bracket v ≤ b v := by
    have hv := ((w t hu).profile.fluxWeight (w t hu).lower (w t hu).upper).pointwise_bound
      (w t hu).diff.continuous v
    rw [Real.norm_of_nonneg ((w t hu).profile.pos v).le] at hv
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ (bracket_ge_one _) (by decide : 2 ≠ (0:ℕ)))
      ((w t hu).profile.pos v).le).trans hv
  refine ⟨fun v => C * b v,((gaussian_integrable_velocity (show 0 < 2*a by positivity)).const_mul
    K).const_mul C,?_,?_⟩
  · intro t hu v
    have hp := ((w t hu).profile.pos v).le
    have h := (le_mul_of_one_le_right hp (bracket_ge_one v)).trans (hρ t hu v)
    rw [Real.norm_of_nonneg hp]
    exact h.trans (le_mul_of_one_le_left (hp.trans h) h₁)
  · intro t hu v
    have h₄ : 0 ≤ ρ t v * bracket v :=
      mul_nonneg ((w t hu.le).profile.pos v).le (bracket_pos _).le
    have aux (x) (hx : x ≤ C) : x * (ρ t v * bracket v) ≤ C * b v :=
      mul_le_mul hx (hρ t hu.le v) h₄ (zero_le_one.trans h₁)
    constructor
    · rw [refFlux,divergence_smooth (d.slice t hu).massFlux hh]
      refine (smoothed_rate_le d.lower d.upper (d.profile t hu.le)
        (d.diff t hu.le) (d.flux t hu.le) hh hh' v).trans ?_
      rw [mul_left_comm]
      exact aux _ h₃
    · have hm : ‖refFlux h u t v‖ ≤ ρ t v * |M| := by
        refine smooth_norm_le (d.diff t hu.le).continuous _ _ fun y _ => ?_
        rw [landauMassFlux,norm_smul,Real.norm_of_nonneg ((d.profile t hu.le).pos _).le]
        exact mul_le_mul_of_nonneg_left (((d.flux t hu.le).weighted_norm
          ((d.profile t hu.le).fluxWeight d.lower d.upper) _).trans (le_abs_self M))
          ((d.profile t hu.le).pos _).le
      refine (mul_le_mul_of_nonneg_left hm (bracket_pos _).le).trans ?_
      exact (show bracket v * (ρ t v * |M|) = |M| * (ρ t v * bracket v) by ring).trans_le
        (aux _ h₂)

end FengWangKac.Sharp.First
