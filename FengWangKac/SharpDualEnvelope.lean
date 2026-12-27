import FengWangKac.SharpDualFarMoment
import FengWangKac.SharpDualNearMoment
import FengWangKac.SharpDualShortScale

/-!
# Conditional envelopes for the two distance ranges
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}

variable {N n r : ℕ} {l H : ℝ} {f : Velocity → ℝ}

def farScale (l H : ℝ) (r : ℕ) :=
  envelopeFactor (farCost l H 1) (farCost l H r) r

def nearScale (l H : ℝ) (r : ℕ) :=
  envelopeFactor (nearCost l H 1) (nearCost l H r) r

theorem far_envelope (hl : 0 < l) (hh : 0 < H) (hf : GaussianProfile l H f)
    (hr : 0 < r) (hN : 0 < N) (hn : N ≤ 4*n) (v : Velocity) :
    Envelope (hf.toPositiveDensity.law : Measure Velocity) n r (far N v) (farScale l H r) := by
  simpa only [mul_one,farScale] using
    (envelope_of_moments (A := farCost l H 1) (far_test hN v)
      (far_nonneg N v) hn hr (farCost_nonneg hl hh hr) (show (0:ℝ) ≤ 1 from zero_le_one)
      (μ := (hf.toPositiveDensity.law : Measure Velocity))
      (by simpa using far_moment hl hh hN (r := 1) zero_lt_one hf v)
      (by simpa using far_moment hl hh hN hr hf v))

theorem near_envelope (hl : 0 < l) (hh : 0 < H) (hf : GaussianProfile l H f)
    (hr : 0 < r) (hN : 0 < N) (hn : N ≤ 4*n) (v : Velocity) :
    Envelope (hf.toPositiveDensity.law : Measure Velocity) n r (near N v)
      (nearScale l H r * shortScale N r) := by
  refine envelope_of_moments (near_test hN v) (near_nonneg N v) hn hr
    (nearCost_pos hl hh hr).le (shortScale_pos hN r).le ?_ ?_
  · simpa using (near_moment hl hh hN (r := 1) zero_lt_one hf v).trans
      (mul_le_mul_of_nonneg_left (shortScale_first hN hr)
        (nearCost_pos hl hh (r := 1) zero_lt_one).le)
  rw [mul_assoc,shortScale_last hN hr]
  exact near_moment hl hh hN hr hf v

end FengWangKac.Sharp.DualFlux
