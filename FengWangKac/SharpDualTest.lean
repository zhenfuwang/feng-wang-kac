import FengWangKac.SharpDualPieces
import FengWangKac.SharpDualSplit

/-!
# Centered Coulomb differences under the inverse eigenvalue weight

The long-range part uses the metric cost at a single endpoint.
The short-range part uses an endpoint bound for the difference quotient.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {N r : ℕ} {l H a P Q : ℝ} {f W : Velocity → ℝ} {R : Configuration N → ℝ}
  {φ : Velocity → Velocity}

def testCost (l H : ℝ) (r : ℕ) :=
  32 * Ghost.pairCost l H r * (farScale l H r + nearScale l H r)

theorem testCost_pos (l H : ℝ) (r : ℕ) : 0 < testCost l H r := by
  have hf : 0 < farScale l H r := envelopeFactor_pos _ _ _
  have hn : 0 < nearScale l H r := envelopeFactor_pos _ _ _
  have hp := Ghost.pairCost_pos l H r
  unfold testCost
  positivity

theorem lifted_estimate (hl : 0 < l) (hH : 0 < H) (hf : GaussianProfile l H f)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1)
    (hN : 8*(3*(r:ℝ)+4) ≤ ↑(N/3)) (hc : Continuous φ)
    (hm : Measurable W) (hw : ∀ x, 0 ≤ W x)
    (hd : ∀ v w, ‖φ v-φ w‖ ≤ ‖v-w‖*(W v+W w))
    (hi : Integrable (cost φ) (hf.toPositiveDensity.law : Measure Velocity))
    (hj : Integrable (fun x => W x ^ 2) (hf.toPositiveDensity.law : Measure Velocity))
    (h : Budget (law (hf.toPositiveDensity.law : Measure Velocity) N)
      R (fun i V => cost φ (V i)) P)
    (h' : Budget (law (hf.toPositiveDensity.law : Measure Velocity) N)
      R (fun i V => W (V i)^2) Q) :
    Estimate (hf.toPositiveDensity.law : Measure Velocity) R a (lifted φ)
      (testCost l H r * (P + shortScale N r * Q)) := by
  let μ := (hf.toPositiveDensity.law : Measure Velocity)
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hn' : (2:ℝ) ≤ ↑(N/3) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hn : 2 ≤ N/3 := by exact_mod_cast hn'
  have h₀ : 0 < N := by omega
  have h₁ : N ≤ 4*(N/3) := by omega
  have hF : 0 < farScale l H r := envelopeFactor_pos _ _ _
  have hG : 0 < nearScale l H r := envelopeFactor_pos _ _ _
  have hS := shortScale_pos h₀ r
  have hfar : TwoSided μ (N/3) r (far N) (farScale l H r) :=
    ⟨far_swap _,far_envelope hl hH hf hr h₀ h₁⟩
  have hnear : TwoSided μ (N/3) r (near N) (nearScale l H r * shortScale N r) :=
    ⟨near_swap _,near_envelope hl hH hf hr h₀ h₁⟩
  have hcost (x) : 0 ≤ cost φ x := metricSq_nonneg _ _
  have hx := split_estimate hl hH hf ha hr har hN (measurable_outer hc.measurable N)
    (cost_measurable hc) hcost hi hF.le (far_nonneg N) h hfar (outer_bound N φ)
  have hy := split_estimate hl hH hf ha hr har hN (measurable_innerPart hc.measurable N)
    (hm.pow_const 2) (fun x => sq_nonneg _) hj (mul_pos hG hS).le (near_nonneg N) h'
    hnear (inner_bound N hw hd)
  have hz := hx.add hy h.meas h.pos
  rw [parts] at hz
  refine ⟨hz.meas,hz.row,hz.integ,hz.bound.trans ?_⟩
  have hP : 0 ≤ P := (integral_nonneg (μ := law μ N)
    (fun V => hcost (V ⟨0,h₀⟩))).trans (h.plain _)
  have hQ : 0 ≤ Q := (integral_nonneg (μ := law μ N)
    (fun V => sq_nonneg (W (V ⟨0,h₀⟩)))).trans (h'.plain _)
  have hC := Ghost.pairCost_pos l H r
  unfold testCost
  linarith only [show 0 ≤ Ghost.pairCost l H r * nearScale l H r * P by positivity,
    show 0 ≤ Ghost.pairCost l H r * farScale l H r * shortScale N r * Q by positivity]

end FengWangKac.Sharp.DualFlux
