import FengWangKac.SharpFirstParticleLimit
import FengWangKac.SharpFirstReferenceLimit

/-!
# The shifted entropy inequality without velocity cutoffs

The constants used in the domination argument may depend on the radius
and on the particle count. Neither appears in the resulting inequality.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology
namespace FengWangKac.Sharp.First

variable {n : ℕ} {hn : 1 ≤ n} {l L G H p M T h : ℝ}
  {P : ℝ → Configuration n → ℝ} {A : ℝ → Configuration n → Configuration n}
  {g u : ℝ → Velocity → ℝ}

def entropyRate (P : Configuration n → ℝ) (A : Configuration n → Configuration n)
    (g f : Velocity → ℝ) (J : Velocity → Velocity) :=
  weakRate P A (psi g f) + referenceRate J (theta g f)

def smoothedRate (P : ℝ → Configuration n → ℝ) (A : ℝ → Configuration n → Configuration n)
    (g u : ℝ → Velocity → ℝ) (h t : ℝ) :=
  entropyRate (P t) (A t) (g t) (smooth h (u t)) (refFlux h u t)

theorem Evolution.chain
    (e : Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T)
    (ht : 0 ≤ T) (d : Reference l L G H u) (hp : 1 < p) (hM : 0 < M)
    (ha : AllPowers u T p M) (hh : 0 < h) (hh' : h ≤ 1) (hr : (n:ℝ) * h^2 ≤ 1)
    (hw : GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) T p M) :
    IntervalIntegrable (smoothedRate P A g u h) volume 0 T ∧
    ∀ t ∈ Icc 0 T, entropy (g t) (smooth h (u t)) - entropy (g 0) (smooth h (u 0)) ≤
      ∫ s in (0:ℝ)..t, smoothedRate P A g u h s := by
  obtain ⟨B,hb,hB⟩ := cutoff_bound
  obtain ⟨D,hD⟩ := e.major_moments d hp hM ha hh hh' hr hw B
  have b := d.smoothed hh hh' 0 le_rfl
  obtain ⟨K,_,hK⟩ := singular_bound (lt_min b.lower zero_lt_one)
    (envelopeCost (lowerScale l L) (upperScale l L)) n
  let X := majorConstant n K D
  let Y := ((2+B)*2+D) * refConstant l L G H
  let c (s : ℝ) := ((n:ℝ) * dissipation (P s) (A s) + X) / n + Y
  have hi : IntegrableOn c (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      ((((e.scores.time.const_mul _).add intervalIntegrable_const).div_const _).add
        intervalIntegrable_const)
  refine e.exhaust ht hi ?_
  filter_upwards [e.scores.spatial,ae_restrict_mem measurableSet_Ioc] with s hs hu
  have w := hD s (Ioc_subset_Icc_self hu)
  have hg := e.regular.smooth s hu.1.le
  have hf := smooth_contDiff (d.diff s hu.1.le).continuous hh
  have hv := e.positive s hu.1.le
  obtain ⟨ig,ng,mg⟩ := e.data s hu.1.le
  have hz := solution_envelope b.lower b.upper b.profile b.diff.continuous hn e.scores.weak
    e.initial hu.1.le
  have he := e.transfer s hu.1.le
  obtain ⟨iw,bw⟩ := w.left hg.continuous ng hv.pos
  obtain ⟨im,bm⟩ := particle_moment hn hz.integrable he.pair.nonneg he.exchangeable
    (e.regular.repr s hu.1.le) w.meas iw bw (hK hz)
  obtain ⟨bp,lp⟩ := particle_limit hn hz.integrable he.pair.nonneg (hz.score_measurable hs.1)
    hs.2 (psi_smooth hg hf ng hv.pos) (truncate_psi hg hf ng hv.pos hB) im bm
  obtain ⟨br,lr⟩ := reference_limit hg hf ng ig mg hv (e.flow.regular s hu.1).continuous
    (abs_nonneg _) (refFlux_norm d h hu.1.le) hb hB w
  exact ⟨fun m => (norm_add_le _ _).trans (add_le_add (bp m) (br m)),lp.add lr⟩

end FengWangKac.Sharp.First
