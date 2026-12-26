import FengWangKac.SharpSmoothRate

/-!
# Smoothed equation and centered scalar defect

Subtract the Landau mass flux of the smoothed density from the
smoothed Landau mass flux. Its divergence is the difference of the
corresponding density rates. Each rate has integral zero.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {l L G H h : ℝ}

/-- Data of a positive-time velocity slice. -/
structure Slice (l L G H : ℝ) (f : Velocity → ℝ) : Prop where
  lower : 0 < l
  upper : 0 < L
  profile : GaussianProfile l L f
  regular : ContDiff ℝ (1+1) f
  flux : FluxBounds f G H

def fluxError (h : ℝ) (f : Velocity → ℝ) (v : Velocity) : Velocity :=
  (smooth h f v)⁻¹ • (smooth h (landauMassFlux f) v - landauMassFlux (smooth h f) v)

def scalarError (h : ℝ) (f : Velocity → ℝ) (v : Velocity) : ℝ :=
  (smooth h (velocityDivergence (landauMassFlux f)) v -
    velocityDivergence (landauMassFlux (smooth h f)) v) / smooth h f v

def lowerScale (l L : ℝ) := l * exp (-2*L) / 2
def upperScale (l L : ℝ) := 2 * L * exp l
def curvatureScale (G H : ℝ) := 4 * (H + G^2) + (2 * G)^2

namespace Slice

theorem diff (d : Slice l L G H f) : Differentiable ℝ f := d.regular.differentiable (by simp)

theorem averaged (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) :
    Slice (lowerScale l L) (upperScale l L) (2 * G) (curvatureScale G H) (smooth h f) := by
  have hl := d.lower
  have hL := d.upper
  exact ⟨by unfold lowerScale; positivity,by unfold upperScale; positivity,
    smooth_profile hl hL d.profile d.diff.continuous hh hh',
    (smooth_contDiff d.diff.continuous hh).of_le
      (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top)),
    smooth_flux hl hL d.profile d.diff d.flux hh hh'⟩

theorem massFlux (d : Slice l L G H f) : ContDiff ℝ 1 (landauMassFlux f) :=
  (d.regular.of_le (by simp)).smul (d.profile.meanFlux_regular d.lower d.upper d.regular d.flux)

theorem massFlux_rate (d : Slice l L G H f) :
    Integrable (velocityDivergence (landauMassFlux f)) ∧
    (∫ v, velocityDivergence (landauMassFlux f) v) = 0 :=
  d.flux.massFlux_integral (d.profile.fluxWeight d.lower d.upper) d.diff d.profile.pos

theorem flux_error_eq (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    smooth h f v • fluxError h f v =
      smooth h (landauMassFlux f) v - landauMassFlux (smooth h f) v := by
  rw [fluxError,smul_inv_smul₀ ((d.averaged hh hh').profile.pos v).ne']

theorem scalar_error_eq (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    smooth h f v * scalarError h f v =
      smooth h (velocityDivergence (landauMassFlux f)) v -
      velocityDivergence (landauMassFlux (smooth h f)) v := by
  rw [scalarError,mul_div_cancel₀ _ ((d.averaged hh hh').profile.pos v).ne']

theorem scalar_error_divergence (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (v : Velocity) : scalarError h f v =
      velocityDivergence (fun w => smooth h f w • fluxError h f w) v / smooth h f v := by
  have h₁ : ContDiff ℝ 1 (smooth h (landauMassFlux f)) :=
    (smooth_contDiff d.massFlux.continuous hh).of_le (by simp)
  simp_rw [d.flux_error_eq hh hh']
  rw [divergence_sub h₁ (d.averaged hh hh').massFlux,divergence_smooth d.massFlux hh]
  rfl

theorem centered (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1) :
    Integrable (fun v => smooth h f v * scalarError h f v) ∧
    (∫ v, smooth h f v * scalarError h f v) = 0 := by
  obtain ⟨hi,he⟩ := d.massFlux_rate
  obtain ⟨hj,hj'⟩ := smooth_integral_signed (divergence_cont d.massFlux) hi h
  obtain ⟨hk,hk'⟩ := (d.averaged hh hh').massFlux_rate
  simp_rw [d.scalar_error_eq hh hh']
  refine ⟨hj.sub hk,?_⟩
  rw [integral_sub hj hk,hj',he,hk',sub_zero]

theorem scalar_error_linear (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (v : Velocity) : |scalarError h f v| ≤
      (2 * linearScale l L G H +
        linearScale (lowerScale l L) (upperScale l L) (2 * G) (curvatureScale G H)) * bracket v := by
  have b := d.averaged hh hh'
  have hp := b.profile.pos v
  rw [← Real.norm_eq_abs,scalarError,norm_div, Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
  refine (norm_sub_le _ _).trans ((add_le_add
    (smoothed_rate_le d.lower d.upper d.profile d.diff d.flux hh hh' v)
    (massFlux_divergence_linear b.lower b.upper b.profile b.diff b.flux v)).trans_eq ?_)
  ring

end Slice

variable {u : ℝ → Velocity → ℝ} {t : ℝ}

theorem smooth_equation (d : ∀ s, 0 < s → Slice l L G H (u s))
    (he : ∀ s, 0 < s → LandauFluxEquationAt u s)
    (hh : 0 < h) (hh' : h ≤ 1) (ht : 0 < t) (v : Velocity) :
    HasDerivAt (fun s => smooth h (u s) v)
      (velocityDivergence (fun w => smooth h (u t) w •
        (meanFlux (smooth h (u t)) w + fluxError h (u t) w)) v) t := by
  have b := d t ht
  have h₁ := smooth_density_time b.lower b.upper (fun s hs => (d s hs).profile)
    (fun s hs => (d s hs).regular) (fun s hs => (d s hs).flux) he hh hh' ht v
  have h₂ : (fun w => smooth h (u t) w • (meanFlux (smooth h (u t)) w + fluxError h (u t) w)) =
      smooth h (landauMassFlux (u t)) := by
    funext w
    rw [smul_add,b.flux_error_eq hh hh']
    exact add_sub_cancel _ _
  rw [h₂,divergence_smooth b.massFlux hh]
  exact h₁

theorem smooth_log_time (d : ∀ s, 0 < s → Slice l L G H (u s))
    (he : ∀ s, 0 < s → LandauFluxEquationAt u s)
    (hh : 0 < h) (hh' : h ≤ 1) (ht : 0 < t) (v : Velocity) :
    HasDerivAt (fun s => log (smooth h (u s) v))
      (meanDefect (smooth h (u t)) v + scalarError h (u t) v) t ∧
    |meanDefect (smooth h (u t)) v + scalarError h (u t) v| ≤
      2 * linearScale l L G H * bracket v := by
  have b := d t ht
  have c := b.averaged hh hh'
  have hp := c.profile.pos v
  have hJ := c.profile.meanFlux_regular c.lower c.upper c.regular c.flux
  have h₁ := smooth_density_time b.lower b.upper (fun s hs => (d s hs).profile)
    (fun s hs => (d s hs).regular) (fun s hs => (d s hs).flux) he hh hh' ht v
  have h₂ : meanDefect (smooth h (u t)) v + scalarError h (u t) v =
      smooth h (velocityDivergence (landauMassFlux (u t))) v / smooth h (u t) v := by
    rw [eq_div_iff hp.ne', mul_comm,mul_add, b.scalar_error_eq hh hh',
      ← meanDefect_divergence c.diff c.profile.pos (hJ.differentiable le_rfl v)]
    exact add_sub_cancel _ _
  rw [h₂]
  refine ⟨h₁.log hp.ne',?_⟩
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,← Real.norm_eq_abs,mul_comm _ (smooth h (u t) v)]
  exact smoothed_rate_le b.lower b.upper b.profile b.diff b.flux hh hh' v

end FengWangKac.Sharp
