import FengWangKac.SharpDualMoment
import FengWangKac.SharpGeometryInverse
import FengWangKac.SharpGeometryAverage
import FengWangKac.SharpGeometryDivergence

/-! # Inverse moments and the averaged divergence of the affine fields -/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost

variable {n r k : ℕ} {l L G H : ℝ} {f : Velocity → ℝ}

def eigenCost (l L : ℝ) (k r : ℕ) := ellCost l L (k*r) ^ (r:ℝ)⁻¹

theorem eigenCost_pos (l L : ℝ) (k r : ℕ) : 0 < eigenCost l L k r :=
  rpow_pos_of_pos (ellCost_pos _ _ _) _

theorem eigen_moment (hl : 0 < l) (hL : 0 < L) (hk : 0 < k) (hr : 0 < r)
    (hn : 8*((k:ℝ)*r+4) ≤ n) (hf : GaussianProfile l L f) :
    Moment (law (hf.toPositiveDensity.law : Measure Velocity) n) r
      (fun V => ((ell V)⁻¹)^k) (eigenCost l L k r) := by
  have he (V : Configuration n) : (((ell V)⁻¹)^k)^r = ell V ^ (-((k:ℝ)*r)) := by
    rw [inv_pow,inv_pow,Real.rpow_neg (ell_nonneg _),Real.rpow_mul (ell_nonneg _),
      Real.rpow_natCast,Real.rpow_natCast]
  obtain ⟨_,hi,hb⟩ := ell_moment hl hL (show 0 < (k:ℝ)*r by positivity) hn hf
  refine ⟨(eigenCost_pos _ _ _ _).le,
    ae_of_all _ (fun V => pow_nonneg (inv_nonneg.mpr (ell_nonneg _)) _),
    (measurable_ell.inv.pow_const _).aemeasurable,?_,?_⟩
  · simp_rw [he]
    exact hi
  simp_rw [he]
  rw [eigenCost,← Real.rpow_natCast,Real.rpow_inv_rpow (ellCost_pos _ _ _).le (by positivity)]
  exact hb

def fifth (V : Configuration n) := √(((ell V)⁻¹)^5)

theorem fifth_sq (V : Configuration n) : fifth V ^ 2 = ((ell V)⁻¹)^5 :=
  Real.sq_sqrt (pow_nonneg (inv_nonneg.mpr (ell_nonneg _)) _)

theorem fifth_measurable : Measurable (fifth (n := n)) :=
  (measurable_ell.inv.pow_const 5).sqrt

theorem fifth_moment (hl : 0 < l) (hL : 0 < L) (hr : 0 < r)
    (hn : 8*(5*(r:ℝ)+4) ≤ n) (hf : GaussianProfile l L f) :
    Moment (law (hf.toPositiveDensity.law : Measure Velocity) n) r
      (fun V => fifth V ^ 2) (eigenCost l L 5 r) := by
  simp_rw [fifth_sq]
  exact eigen_moment hl hL (by decide) hr (by simpa using hn) hf

def averageCost (G : ℝ) (r : ℕ) := copyCost r * (9+2*G)^2

theorem mean_moment (hn : 0 < n) (hr : 0 < r) (hf : PositiveDensity f)
    (h : FluxBounds f G H) (hd : Differentiable ℝ f) :
    Moment (law (hf.law : Measure Velocity) n) r
      (fun V => ‖meanWeightedDiv f V‖^2) (averageCost G r / n) :=
  bounded_average hn hr (measurable_weightedDiv h).stronglyMeasurable
    (integrable_weightedDiv h _) (centered_weightedDiv h hd hf)
    (fun v => pow_le_pow_left₀ (norm_nonneg _) (norm_weightedDiv h v) 2) (sq_nonneg _)

end FengWangKac.Sharp.DualFlux
