import FengWangKac.BoltzmannHSEStrip
import FengWangKac.BoltzmannSphereEnlarge

/-! # Uniform control of high density sets on all finite hard-sphere evolutions

Entropy is measured relative to a fixed normalized Gaussian. The choice of
threshold is independent of the evolving Gaussian constants and the time.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}


theorem Strip.entropy_le (hu : Strip u T C a E) (hg : TwoGaussians g c' C' a' A')
    (hp : PositiveDensity g) (hm : Measurable g) (he : Equilibrium g) :
    Integrable (fun v => ell (u T v) (g v)) ∧
    (∫ v, ell (u T v) (g v)) ≤ velocityEntropy (u 0) g := by
  obtain ⟨c,A,h⟩ := hu.curve
  have ht := right_mem_Icc.mpr hu.time
  have hb := h.bounds _ ht
  have hl := lt_min hb.lower_pos hg.lower_pos
  have ha := lt_min hb.decay hg.decay
  have hv : GaussianCurve u T (min c c') (max C C') (min a a') (max A A') :=
    ⟨hu.time,hu.measurable,h.density,fun _ hr => gaussian_enlarge (h.bounds _ hr) hl ha
      (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)⟩
  have hg' := gaussian_enlarge hg hl ha (min_le_right _ _) (le_max_right C _)
    (min_le_right _ _) (le_max_right A _)
  refine ⟨ell_int (hv.bounds _ ht) hg' (h.density _ ht) hp,?_⟩
  obtain ⟨hi,heq⟩ := HardRelaxation.entropy_balance hv hu.solves hg' hp hm he
  rw [ell_eq (hv.bounds _ ht) hg' (h.density _ ht) hp,heq]
  apply add_le_of_nonpos_right
  have hi' := intervalIntegral.integral_mono_on hu.time hi (intervalIntegrable_const (c := 0))
    (fun _ hr => mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity : 0 ≤ (16*π)⁻¹)) (production_nonneg (h.density _ hr)))
  simpa using hi'

theorem entropy_tail_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hL : y ≤ C)
    (D : ℝ) : D * (if exp (D+1) * C ≤ x then x else 0) ≤ ell x y := by
  split_ifs with h
  · have hl : exp (D+1) ≤ x/y := (le_div_iff₀ hy).mpr
      ((mul_le_mul_of_nonneg_left hL (exp_pos _).le).trans h)
    have hl' : D+1 ≤ log (x/y) := by
      simpa using log_le_log (exp_pos _) hl
    unfold ell
    linarith only [mul_le_mul_of_nonneg_left hl' hx,hy]
  rw [mul_zero]
  exact ell_nonneg hx hy

theorem tight_density {ε : ℝ} (_hf : TwoGaussians f c C a A) (E : ℝ) (hε : 0 < ε) :
    ∃ K > (0:ℝ), ∀ T C' a' u, Strip u T C' a' E → u 0 = f →
      ∀ t ∈ Icc 0 T, (∫ v, if K ≤ u t v then u t v else 0) ≤ ε := by
  let g := thermal 1 0
  have hg : TwoGaussians g (thermalScale 1) (thermalScale 1) (1/(2*1)) (1/(2*1)) := by
    have h := thermalScale_pos zero_lt_one
    exact ⟨h,h,by norm_num,by norm_num,fun v => by simp [g,thermal],fun v => by simp [g,thermal]⟩
  have hb (v : Velocity) : g v ≤ thermalScale 1 := by
    refine (hg.upper v).trans ?_
    unfold bell
    exact mul_le_of_le_one_right hg.upper_pos.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hg.decay.le) (sq_nonneg _)))
  let D := (1 + |velocityEntropy f g|)/ε
  have hD : 0 < D := by unfold D; positivity
  let K := exp (D+1) * thermalScale 1
  refine ⟨K,mul_pos (exp_pos _) hg.upper_pos,fun T C' a' u hu hi t ht => ?_⟩
  have hv := hu.restrict ht
  obtain ⟨hI,hL⟩ := hv.entropy_le hg (thermal_density zero_lt_one 0)
    (continuous_thermal 1 0).measurable (thermal_equilibrium 1 0)
  rw [hi] at hL
  let F (v : Velocity) := if K ≤ u t v then u t v else 0
  obtain ⟨_,_,hh⟩ := hu.curve
  have hr : Integrable F :=
    (hh.density _ ht).integrable.indicator (measurableSet_le measurable_const (hu.slice t))
  apply le_of_mul_le_mul_left _ hD
  rw [← integral_const_mul]
  refine (integral_mono (hr.const_mul D) hI
    (fun v => entropy_tail_cost ((hu.kinetic _ ht).nonneg v) (hg.pos v) (hb v) D)).trans
      (hL.trans ?_)
  unfold D
  rw [div_mul_cancel₀ _ hε.ne']
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

end FengWangKac.Boltzmann.HSE
