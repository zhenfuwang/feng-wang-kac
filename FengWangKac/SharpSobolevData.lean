import FengWangKac.SharpSobolevDensity
import FengWangKac.InitialControl

/-! # From distributional data to the initial comparison inequalities -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}
variable {J K : ℝ} {f : Velocity → ℝ}

open Sobolev

/-- The logarithmic derivative bounds are almost everywhere bounds on
weak derivatives. The density is evaluated in its continuous representative
whenever it is used as the trace of a Landau solution. -/
structure SobolevData (L J K : ℝ) (f : Velocity → ℝ) : Prop where
  pos : ∀ v, 0 < f v
  mass : (∫ v, f v) = 1
  momentum : (∫ v, f v • v) = 0
  energy : (∫ v, ‖v‖^2 * f v) = 3
  gaussian : ∀ v, f v ≤ L * exp (-‖v‖^2/L)
  weak : ∃ a b, WeakLog J K (logDensity f) a b

namespace SobolevData

variable {J K : ℝ} {f : Velocity → ℝ}

/-- These are comparison constants. The last two derivative envelopes
allow for convolution on balls of radius at most one. -/
def bounds (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) : InitialBounds :=
  ⟨log L,4*(2*J)^2,L,2*J,curvature J K,hL,by positivity,curvature_pos hK J⟩

theorem control (h : SobolevData L J K f) (hc : Continuous f)
    (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) : InitialControl (bounds hL hJ hK) f := by
  obtain ⟨a,b,hw⟩ := h.weak
  have hu : Continuous (logDensity f) := hc.log fun v => (h.pos v).ne'
  refine ⟨⟨h.pos,h.mass,h.momentum,h.energy,h.gaussian,hw.diff hu hJ.le hK.le,
    hw.grad_le hu hJ.le hK.le⟩,?_⟩
  intro z R B hb x hx y hy
  have he : (fun v => exp (logDensity f v)) = f := funext fun v => exp_log (h.pos v)
  have hb' (w) (hw : w ∈ Metric.closedBall z R) :
      curvature J K * bracket w^2 * exp (logDensity f w) ≤ B := by
    rw [congrFun he w]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg (2*J))) (sq_nonneg _)) (h.pos w).le).trans (hb w hw)
  simpa only [he] using hw.density_lip hu hJ.le hK.le hb' hx hy

end SobolevData

end FengWangKac.Sharp
