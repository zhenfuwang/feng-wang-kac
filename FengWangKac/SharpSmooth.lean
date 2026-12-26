import FengWangKac.SharpSmoothBounds
import FengWangKac.SharpSmoothRatios
import FengWangKac.InitialHessianBound
import FengWangKac.LandauUpperTraceRates

/-!
# The smoothed comparison on the original time interval

This is the smoothing lemma of Section 3 of the sharp local entropy
manuscript. The radius may be any real number in (0,1]. All constants
are chosen before the solution, time and radius. At zero only spatial
estimates and ratio bounds are used.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp

structure Reference (l L G H : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  lower : 0 < l
  upper : 0 < L
  profile : ∀ t, 0 ≤ t → GaussianProfile l L (u t)
  diff : ∀ t, 0 ≤ t → Differentiable ℝ (u t)
  flux : ∀ t, 0 ≤ t → FluxBounds (u t) G H
  space : ∀ t, 0 < t → ContDiff ℝ (1+1) (u t)
  equation : ∀ t, 0 < t → LandauFluxEquationAt u t

variable {l L G H h p : ℝ} {u : ℝ → Velocity → ℝ}

theorem Reference.slice (r : Reference l L G H u) (t : ℝ) (ht : 0 < t) :
    Slice l L G H (u t) :=
  ⟨r.lower,r.upper,r.profile t ht.le,r.space t ht,r.flux t ht.le⟩

theorem Reference.smoothed (r : Reference l L G H u) (hh : 0 < h) (hh' : h ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    Slice (lowerScale l L) (upperScale l L) (2 * G) (curvatureScale G H) (smooth h (u t)) := by
  have hl := r.lower
  have hL := r.upper
  exact ⟨by unfold lowerScale; positivity,by unfold upperScale; positivity,
    smooth_profile hl hL (r.profile t ht) (r.diff t ht).continuous hh hh',
    (smooth_contDiff (r.diff t ht).continuous hh).of_le
      (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top)),
    smooth_flux hl hL (r.profile t ht) (r.diff t ht) (r.flux t ht) hh hh'⟩

structure SmoothedEquations (u : ℝ → Velocity → ℝ) (h t C D : ℝ) : Prop where
  equation : ∀ v, HasDerivAt (fun s => smooth h (u s) v)
    (velocityDivergence (fun w => smooth h (u t) w •
      (meanFlux (smooth h (u t)) w + fluxError h (u t) w)) v) t
  logarithm : ∀ v, HasDerivAt (fun s => log (smooth h (u s) v))
    (meanDefect (smooth h (u t)) v + scalarError h (u t) v) t ∧
    |meanDefect (smooth h (u t)) v + scalarError h (u t) v| ≤ D * bracket v
  divergence : ∀ v, scalarError h (u t) v =
    velocityDivergence (fun w => smooth h (u t) w • fluxError h (u t) w) v /
      smooth h (u t) v
  errors : ∀ v, ‖fluxError h (u t) v‖ ≤ C * h^2 * bracket v^2 * exp (C * h * bracket v) ∧
    |scalarError h (u t) v| ≤ C * min (bracket v) (h * bracket v^2 * exp (C * h * bracket v))
  centered : Integrable (fun v => smooth h (u t) v * scalarError h (u t) v) ∧
    (∫ v, smooth h (u t) v * scalarError h (u t) v) = 0

theorem Reference.equations (r : Reference l L G H u) (hh : 0 < h) (hh' : h ≤ 1)
    (t : ℝ) (ht : 0 < t) : SmoothedEquations u h t
      (comparisonScale l L G H) (2 * linearScale l L G H) :=
  ⟨smooth_equation r.slice r.equation hh hh' ht,
    smooth_log_time r.slice r.equation hh hh' ht,
    (r.slice t ht).scalar_error_divergence hh hh',
    (r.slice t ht).uniform_errors hh hh',
    (r.slice t ht).centered hh hh'⟩

theorem reference_of_original (a : InitialBounds) :
    ∃ l > (0 : ℝ), ∃ L > (0 : ℝ), ∃ G > (0 : ℝ), ∃ H > (0 : ℝ),
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
        ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
        Reference l L G H u := by
  obtain ⟨l,hl,L,hL,G,hG,H,hH,hb⟩ := LandauUpperTrace.uniform_estimates a
  obtain ⟨b,hc⟩ := LandauUpperTrace.classical_inputs a
  refine ⟨l,hl,L,hL,G,hG,H,hH,?_⟩
  intro u σ hi hf hs hu
  have h := hf.upper_trace hi hs hu
  refine ⟨hl,hL,fun t ht => (hb u h t ht).1,?_,fun t ht => (hb u h t ht).2,
    hf.space,(hc u h).divergence⟩
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · exact hi.differentiable
  · exact (hf.space t ht).differentiable (by simp)

/-- Uniform smoothing on the full time interval, for every finite moment order. -/
theorem smooth_lemma (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hp : 1 ≤ p) :
    ∃ C > (0 : ℝ), ∀ u, Reference l L G H u → ∀ h : ℝ, 0 < h → h ≤ 1 →
      (∀ t, 0 ≤ t →
        Slice (lowerScale l L) (upperScale l L) (2 * G) (curvatureScale G H) (smooth h (u t)) ∧
        Integrable (fun v => |smooth h (u t) v / u t v - 1| ^ p * u t v) ∧
        Integrable (fun v => |u t v / smooth h (u t) v - 1| ^ p * smooth h (u t) v) ∧
        weightedNorm (u t) (fun v => smooth h (u t) v / u t v - 1) p +
          weightedNorm (smooth h (u t)) (fun v => u t v / smooth h (u t) v - 1) p ≤ C * h^2) ∧
      (∀ t, 0 < t → SmoothedEquations u h t
        (comparisonScale l L G H) (2 * linearScale l L G H)) := by
  obtain ⟨C,hC,hr⟩ := smooth_ratios hl hL G H hp
  exact ⟨C,hC,fun u r h hh hh' =>
    ⟨fun t ht => ⟨r.smoothed hh hh' t ht,
      hr (r.profile t ht) (r.diff t ht) (r.flux t ht) hh hh'⟩,r.equations hh hh'⟩⟩

end FengWangKac.Sharp
