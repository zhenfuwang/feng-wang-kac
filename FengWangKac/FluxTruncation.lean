import FengWangKac.FluxDerivative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Truncation of the collision flux

The smooth cutoff and the decomposition of the vector fields in Definition 4.3.
The scalar mean-field defects are written in the expanded form used in Lemma 4.5.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace ContDiff

namespace FengWangKac

def velocityDivergence (X : Velocity → Velocity) (v : Velocity) : ℝ :=
  ∑ k : Fin 3, gradient (fun w => X w k) v k

def meanDefect (f : Velocity → ℝ) (v : Velocity) : ℝ :=
  velocityDivergence (meanFlux f) v + ⟪meanFlux f v, logGradient f v⟫_ℝ

def fluxCutoff (R : ℝ) (v : Velocity) : ℝ :=
  smoothTransition (2 - bracket v / R)

def smallFlux (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) : Velocity :=
  (fluxCutoff R v * fluxCutoff R w) • collisionFlux f v w

def largeFlux (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) : Velocity :=
  (1 - fluxCutoff R v * fluxCutoff R w) • collisionFlux f v w

def smallMeanFlux (f : Velocity → ℝ) (R : ℝ) (v : Velocity) : Velocity :=
  ∫ w, f w • smallFlux f R v w

def largeMeanFlux (f : Velocity → ℝ) (R : ℝ) (v : Velocity) : Velocity :=
  ∫ w, f w • largeFlux f R v w

def smallMeanDefect (f : Velocity → ℝ) (R : ℝ) (v : Velocity) : ℝ :=
  velocityDivergence (smallMeanFlux f R) v + ⟪smallMeanFlux f R v, logGradient f v⟫_ℝ

def largeMeanDefect (f : Velocity → ℝ) (R : ℝ) (v : Velocity) : ℝ :=
  velocityDivergence (largeMeanFlux f R) v + ⟪largeMeanFlux f R v, logGradient f v⟫_ℝ

theorem collisionFlux_split (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :
    collisionFlux f v w = smallFlux f R v w + largeFlux f R v w := by
  rw [smallFlux, largeFlux, ← add_smul, add_sub_cancel, one_smul]

theorem fluxCutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (fluxCutoff R) := by
  have hb : ContDiff ℝ ∞ bracket :=
    (contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).sqrt
      (fun v => by dsimp; positivity)
  exact smoothTransition.contDiff.comp (contDiff_const.sub (hb.div_const R))

theorem fluxCutoff_nonneg (R : ℝ) (v : Velocity) : 0 ≤ fluxCutoff R v :=
  smoothTransition.nonneg _

theorem fluxCutoff_le_one (R : ℝ) (v : Velocity) : fluxCutoff R v ≤ 1 :=
  smoothTransition.le_one _

theorem fluxCutoff_one {R : ℝ} {v : Velocity} (hv : bracket v ≤ R) :
    fluxCutoff R v = 1 := by
  have hr := (bracket_pos v).trans_le hv
  exact smoothTransition.one_of_one_le (by linarith [(div_le_one hr).mpr hv])

theorem fluxCutoff_zero {R : ℝ} (hr : 0 < R) {v : Velocity} (hv : 2 * R ≤ bracket v) :
    fluxCutoff R v = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hr).mpr hv))

end FengWangKac
