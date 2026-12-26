import FengWangKac.PairDefectTruncatedMean
import FengWangKac.LandauLocalRates

/-!
# Pointwise pair and mean defects along the classical Landau solution

The full and truncated identities hold on every nonnegative time slice,
including the initial one. The additional identification with the time
derivative uses the evolution equation at positive times.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

/-- The normalized divergence identities and the partner average for a pair flux. -/
structure PairDefectLaw (f : Velocity → ℝ) (T : Velocity → Velocity → Velocity)
    (J : Velocity → Velocity) (φ : Velocity → Velocity → ℝ) (ψ : Velocity → ℝ) : Prop where
  pair : ∀ v w, v ≠ w → φ v w =
    pairFluxDivergence (fun x y => (f x * f y) • T x y) v w / (f v * f w)
  mean : ∀ v, ψ v = velocityDivergence (fun x => f x • J x) v / f v
  average : ∀ v, Integrable (fun w => φ v w * f w) ∧ (∫ w, φ v w * f w) = ψ v

structure PairDefectLaws (f : Velocity → ℝ) : Prop where
  full : PairDefectLaw f (collisionFlux f) (meanFlux f) (pairDefect f) (meanDefect f)
  small : ∀ R, 0 < R → PairDefectLaw f (smallFlux f R) (smallMeanFlux f R)
    (smallPairDefect f R) (smallMeanDefect f R)
  large : ∀ R, 0 < R → PairDefectLaw f (largeFlux f R) (largeMeanFlux f R)
    (largePairDefect f R) (largeMeanDefect f R)
  pair_split : ∀ R v w, v ≠ w →
    pairDefect f v w = smallPairDefect f R v w + largePairDefect f R v w
  mean_split : ∀ R v, meanDefect f v = smallMeanDefect f R v + largeMeanDefect f R v

theorem FluxBounds.pair_defect_laws {f : Velocity → ℝ} {G H K α : ℝ}
    (h : FluxBounds f G H) (hw : FluxWeight f K α) (hd : Differentiable ℝ f)
    (hp : ∀ x, 0 < f x) : PairDefectLaws f := by
  have hh (J : Velocity → Velocity) (hJ : Differentiable ℝ J) (v : Velocity) :
      velocityDivergence J v + inner ℝ (J v) (logGradient f v) =
        velocityDivergence (fun x => f x • J x) v / f v := by
    rw [velocityDivergence_smul (hd v) (hJ v),gradient_eq_density_smul_logGradient hd hp,
      real_inner_smul_left,real_inner_comm (logGradient f v),← mul_add,
      mul_div_cancel_left₀ _ (hp v).ne']
  have he (v w : Velocity) : f v * f w ≠ 0 := (mul_pos (hp v) (hp w)).ne'
  refine ⟨⟨?_,hh _ (h.weightedFlux_diff hw),h.pairDefect_mean hw hd hp⟩,
    fun R hR => ⟨?_,hh _ (h.smallMeanFlux_diff hw R),h.smallPairDefect_mean hw hd hp hR⟩,
    fun R hR => ⟨?_,hh _ (h.largeMeanFlux_diff hw R),h.largePairDefect_mean hw hd hp hR⟩,
    fun R _ _ => h.pairDefect_split R,h.meanDefect_split hw⟩
  · intro v w hne
    rw [h.pairDefect_divergence hd hp hne,mul_div_cancel_left₀ _ (he v w)]
  · intro v w hne
    rw [h.smallPairDefect_divergence hd hp R hne,mul_div_cancel_left₀ _ (he v w)]
  · intro v w hne
    rw [h.largePairDefect_divergence hd hp R hne,mul_div_cancel_left₀ _ (he v w)]

variable {a : InitialBounds} {b : LandauBounds} {u : ℝ → Velocity → ℝ}
  {σ : ℝ → Velocity → DiffusionFrame} {t : ℝ}

theorem ClassicalInputs.pair_defect_laws (h : ClassicalInputs a b u) (ht : 0 ≤ t) :
    PairDefectLaws (u t) := by
  obtain ⟨l,hl,U,hU,hp⟩ := ClassicalInputs.profiles a b
  have hw := (hp u h t ht).fluxWeight hl hU
  rcases ht.eq_or_lt with rfl | ht
  · exact h.initial.fluxBounds.pair_defect_laws hw h.initial.differentiable h.initial.pos
  · exact (h.flux t ht).pair_defect_laws hw ((h.space t ht).differentiable (by simp))
      (h.pos t ht.le)

/-- Definitions 4.1 and 4.3 under the same hypotheses as the rates. -/
theorem IsClassicalLandauSolution.pair_defect_laws (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) (ht : 0 ≤ t) : PairDefectLaws (u t) := by
  obtain ⟨_,hc⟩ := LandauUpperTrace.classical_inputs a
  exact (hc u (h.upper_trace hi hs hb)).pair_defect_laws ht

/-- The mean in Lemma 3.4 is the logarithmic time derivative at every velocity. -/
theorem IsClassicalLandauSolution.pair_defect_time (h : IsClassicalLandauSolution u σ)
    (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) (ht : 0 < t) (v : Velocity) :
    Integrable (fun w => pairDefect (u t) v w * u t w) ∧
    (∫ w, pairDefect (u t) v w * u t w) = meanDefect (u t) v ∧
    HasDerivAt (fun s => log (u s v)) (∫ w, pairDefect (u t) v w * u t w) t := by
  obtain ⟨_,hc⟩ := LandauUpperTrace.classical_inputs a
  have hu := hc u (h.upper_trace hi hs hb)
  have hl := (hu.pair_defect_laws ht.le).full
  obtain ⟨ha,he⟩ := hl.average v
  refine ⟨ha,he,?_⟩
  rw [he,hl.mean]
  exact (hu.divergence t ht v).log (hu.pos t ht.le v).ne'

end FengWangKac
