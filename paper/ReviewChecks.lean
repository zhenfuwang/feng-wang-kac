import FengWangKac.SharpFirstChain
import FengWangKac.SharpFirstRealization
import FengWangKac.SharpSobolevCommon
import FengWangKac.SharpSobolevSmoothing
import FengWangKac.SharpSmoothedRate
import FengWangKac.SharpSmoothLocalRates
import FengWangKac.SharpSobolevLaw
import FengWangKac.EmpiricalRate
import FengWangKac.SharpSobolevFullRate
import FengWangKac.SharpUniformFromInitial
import FengWangKac.SharpOptimalFromInitial
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Lean.Util.CollectAxioms

/-!
# Supplementary checks for the Kac–Landau manuscript

Run with `lake env lean paper/ReviewChecks.lean` from the project root.
We use the definitions of the main formalization. In Section 12 the
manuscript compares the original and shifted entropies with factor four.
Here the comparison includes the zero-density endpoint and is integrated
for the actual first marginal. We then prove the exact integrated chain
rule, retain the first marginal action (Proposition 13.2), and recover
the weak-data block bounds by the direct route in Section 14. We also
check the empirical estimate for Borel tests and the endpoint statements
in Section 1. For Section 15, we keep the time factor in the moving-power
estimate of Section 9 and prove the uniform short-time correction under
weak initial bounds. Finally we check the angular trace computation and
the centered entropy identity for every particle count at least two.
The final command compares the full theorem types of
the two direct block estimates with those in the original development.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp.Manuscript

private lemma remainder_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt entropyRemainder (log x) x := by
  simpa only [entropyRemainder, add_sub_cancel_right] using
    (((hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id' x)).add_const 1)

private lemma shifted_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt shiftedEntropy (log ((1 + x) / 2)) x := by
  rw [show shiftedEntropy = fun t => 2 * entropyRemainder ((1+t)/2) from
    funext shiftedEntropy_eq]
  have hb : 0 < (1+x)/2 := by positivity
  have hf := ((hasDerivAt_id' x).const_add 1).div_const 2
  convert ((remainder_deriv hb).comp x hf).const_mul 2 using 1
  ring

/-- On the lower interval the shifted entropy controls the unweighted square. -/
lemma below_one {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (r-1)^2 ≤ 4 * shiftedEntropy r := by
  let F := fun x : ℝ => 4 * shiftedEntropy x - (x-1)^2
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (4 * log ((1+x)/2) - 2*(x-1)) x := by
    convert ((shifted_deriv hx.1).const_mul 4).sub
      (((hasDerivAt_id' x).sub_const 1).pow 2) using 1
    norm_num
  have hmono : AntitoneOn F (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => 4 * log ((1+x)/2) - 2*(x-1)) (convex_Icc 0 1)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx' : 0 ≤ x := (interior_subset hx).1
    linarith only [log_le_sub_one_of_pos (show 0 < (1+x)/2 by positivity)]
  have h := hmono (show r ∈ Icc (0:ℝ) 1 from ⟨hr,hr'⟩)
    (right_mem_Icc.mpr zero_le_one) hr'
  have hz : F 1 = 0 := by norm_num [F, shiftedEntropy]
  rw [hz] at h
  exact sub_nonneg.mp h

/-- Above one, arithmetic-geometric mean gives a stronger factor two. -/
lemma above_one {r : ℝ} (hr : 1 ≤ r) :
    entropyRemainder r ≤ 2 * shiftedEntropy r := by
  let F := fun x : ℝ => 2 * shiftedEntropy x - entropyRemainder x
  have hd (x : ℝ) (hx : x ∈ Ici (1:ℝ)) :
      HasDerivAt F (2 * log ((1+x)/2) - log x) x := by
    have hx' : 0 < x := zero_lt_one.trans_le hx
    exact ((shifted_deriv hx'.le).const_mul 2).sub (remainder_deriv hx')
  have hmono : MonotoneOn F (Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => 2 * log ((1+x)/2) - log x) (convex_Ici 1)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans_le (interior_subset hx)
    have h := log_le_log hx' (show x ≤ ((1+x)/2)^2 by nlinarith [sq_nonneg (x-1)])
    rw [log_pow, Nat.cast_ofNat] at h
    exact sub_nonneg.mpr h
  have h := hmono (left_mem_Ici : (1:ℝ) ∈ Ici 1) (mem_Ici.mpr hr) hr
  have hz : F 1 = 0 := by norm_num [F, shiftedEntropy, entropyRemainder]
  rw [hz] at h
  exact sub_nonneg.mp h

/-- Both lower bounds and the upper bound on the entropy in Section 12. -/
theorem shifted_bounds {r : ℝ} (hr : 0 ≤ r) :
    (r-1)^2 / (4*(1+r)) ≤ shiftedEntropy r ∧
    entropyRemainder r / 4 ≤ shiftedEntropy r ∧ shiftedEntropy r ≤ entropyRemainder r := by
  refine ⟨?_,?_,(shiftedEntropy_bounds hr).2.2⟩
  · rw [div_le_iff₀ (by positivity)]
    rcases le_total r 1 with h | h
    · have hn : 0 ≤ shiftedEntropy r := by
        linarith only [below_one hr h, sq_nonneg (r-1)]
      nlinarith only [below_one hr h, mul_nonneg hr hn]
    · have hx := mul_le_mul_of_nonneg_left (above_one h) (show 0 ≤ 2*(1+r) by positivity)
      nlinarith only [hx, entropyRemainder_quadratic hr]
  · rcases le_total r 1 with h | h
    · linarith only [entropyRemainder_upper hr, below_one hr h]
    · linarith only [above_one h, entropyRemainder_nonneg hr]

/-- The comparison for the first marginal with the same interface as First.compare. -/
theorem first_entropy_comparison {n : ℕ} {P : Configuration n → ℝ} {f g : Velocity → ℝ}
    (hn : 1 ≤ n) (hp : EntropyPair P (tensorDensity f))
    (hf : PositiveDensity f) (hg : g =ᵐ[volume] oneVelocity hn P) :
    Integrable (fun v => First.value (g v) (f v)) ∧
    0 ≤ First.entropy g f ∧ First.entropy g f ≤ firstEntropy hn P f ∧
    firstEntropy hn P f ≤ 4 * First.entropy g f := by
  obtain ⟨hi,h₀,h₁,_⟩ := First.compare hn hp hf hg
  refine ⟨hi,h₀,h₁,?_⟩
  obtain ⟨hj,he⟩ := First.remainder hn hp hf hg
  obtain ⟨_,hng,_⟩ := oneVelocity_data hn hp hf
  unfold First.entropy
  rw [← he, ← integral_const_mul]
  refine integral_mono_ae hj (hi.const_mul 4) ?_
  filter_upwards [hg,hng] with v hgv hnv
  have hx : 0 ≤ g v := hgv.symm ▸ hnv
  have h := (shifted_bounds (div_nonneg hx (hf.pos v).le)).2.1
  unfold First.value
  linarith only [mul_le_mul_of_nonneg_left h (hf.pos v).le]

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open First Filter
open scoped ContDiff Topology

/-! ## Equality in the integrated chain rule

A frozen test can also be used at the left endpoint. We apply the
existing right-endpoint argument to both densities read backwards.
Only the two weak test identities change sign. No backward particle
semigroup or regularity of the score in time is required.
-/

variable {T t : ℝ} {g f ψ : ℝ → Velocity → ℝ}

/-- Extend the reflected functions by their initial trace after time t. -/
private def back (t : ℝ) (g : ℝ → Velocity → ℝ) (s : ℝ) := g (max 0 (t-s))

private lemma back_eq (g : ℝ → Velocity → ℝ) {s : ℝ} (hs : s ≤ t) :
    back t g s = g (t-s) := by
  rw [back, max_eq_right (sub_nonneg.mpr hs)]

private lemma back_spatial (t : ℝ) (h : Spatial 2 g) : Spatial 2 (back t g) := by
  refine ⟨fun _ _ => h.smooth _ (le_max_left _ _), fun I hi => ?_⟩
  have hc : Continuous (fun z : ℝ × Velocity => (max (0:ℝ) (t-z.1), z.2)) := by
    fun_prop
  exact (h.cont I hi).comp hc.continuousOn (fun _ _ => ⟨mem_Ici.mpr (le_max_left _ _), mem_univ _⟩)

private lemma smaller_family (h : TestFamily ψ T) (ht : t ≤ T) : TestFamily ψ t := by
  have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
  obtain ⟨G,H,hb⟩ := h.bounds
  exact ⟨fun _ hu => h.smooth _ (hs hu),fun _ hu => h.compact _ (hs hu),
    ⟨G,H,fun _ hu => hb _ (hs hu)⟩,fun v => (h.continuous v).mono hs⟩

private lemma frozen_back (ht : t ∈ Icc 0 T) (k : TestFamily ψ T)
    {R : ℝ → (Velocity → ℝ) → ℝ}
    (law : ∀ φ, TestFamily φ T → FrozenLaw g φ (fun s r => R s (φ r)) T) :
    FrozenLaw (back t g) ψ (fun s r => -R (t-s) (ψ r)) t := by
  constructor
  · intro a b ha hab hb
    have hu : b ∈ Ioc 0 T := ⟨ha.trans_lt hab, hb.trans ht.2⟩
    obtain ⟨G,H,hbnd⟩ := k.bounds
    have hk : TestFamily (fun _ => ψ b) T :=
      ⟨fun _ _ => k.smooth b hu,fun _ _ => k.compact b hu,
        ⟨G,H,fun _ _ => hbnd b hu⟩,fun _ => continuousOn_const⟩
    have hlt : t-b < t-a := sub_lt_sub_left hab _
    obtain ⟨hi,he⟩ := (law _ hk).test (t-b) (t-a) (sub_nonneg.mpr hb) hlt
      ((sub_le_self _ ha).trans ht.2)
    have hf : IntervalIntegrable (fun u => R u (ψ b)) volume (t-b) (t-a) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr hi
    constructor
    · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      simpa only [sub_sub_cancel] using (hf.comp_sub_left t).symm.neg
    · rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (fun u => R u (ψ b)),
        intervalIntegral.integral_of_le hlt.le, he, neg_sub, back_eq g hb,
        back_eq g (hab.le.trans hb)]
  · obtain ⟨m,hm,hd⟩ := (law _ k).dominated
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (hm.mono_set (Ioc_subset_Ioc_right ht.2))
    have hi' : IntervalIntegrable (fun s => m (t-s)) volume 0 t := by
      simpa using (hi.comp_sub_left t).symm
    refine ⟨_, (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hi', ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioc] at hd
    rw [← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hd] with s hs
    intro hst
    have hst' : t-s ∈ Ioc 0 T := ⟨sub_pos.mpr hst.2,(sub_le_self t hst.1.le).trans ht.2⟩
    have hz := hs hst'
    have sub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    refine ⟨(hz.1.mono sub).neg, fun r hr => ?_⟩
    rw [norm_neg]
    exact hz.2 r (sub hr)

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open First Filter
open scoped ContDiff Topology

variable {n : ℕ} {hn : 1 ≤ n} {P : ℝ → Configuration n → ℝ}
  {A : ℝ → Configuration n → Configuration n} {g f : ℝ → Velocity → ℝ}
  {J : ℝ → Velocity → Velocity} {T t : ℝ} {χ : Velocity → ℝ}

set_option maxHeartbeats 600000 in
/-- The compact chain rule in both directions, including time zero. -/
theorem compact_chain_eq (e : Evolution hn P A g f J T) (ht : t ∈ Icc 0 T)
    (hχ : ∀ v, 0 ≤ χ v) (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    localValue χ (g t) (f t) - localValue χ (g 0) (f 0) =
      ∫ s in (0:ℝ)..t, localRate P A g f J χ s := by
  have hT := ht.1.trans ht.2
  refine le_antisymm ((e.local_chain hT hχ hc hk).2 t ht) ?_
  have hg (r : ℝ) := e.data (max 0 (t-r)) (le_max_left _ _)
  have hf (r : ℝ) := e.positive (max 0 (t-r)) (le_max_left _ _)
  obtain ⟨ha,hb⟩ := spatial_tests (back_spatial t (spatial_of_regular e.regular 2))
    (back_spatial t e.spatial) (fun r _ => (hg r).2.1) (fun r _ => (hf r).pos) hc
  have hψ := ha.family hk.isCompact (fun _ _ v hv =>
    subset_tsupport χ (show χ v ≠ 0 from fun hx => hv (by simp [localSlope,hx]))) T
  have hθ := hb.family hk.isCompact (fun _ _ v hv =>
    subset_tsupport χ (show χ v ≠ 0 from fun hx => hv (by simp [localOffset,hx]))) T
  have rP := frozen_back ht hψ (g := g) (R := fun s φ => weakRate (P s) (A s) φ)
    (fun _ k => e.scores.particle hT (fun u hu => (e.transfer u hu).exchangeable)
      e.regular.repr k)
  have rF := frozen_back ht hθ (g := f) (R := fun s φ => referenceRate (J s) φ)
    (fun _ k => e.flow.reference k)
  have hu := (First.local_chain (g := back t g) (f := back t f) ht.1 hχ hc.continuous hk
    (fun r _ => ⟨(hg r).1,ae_of_all _ (hg r).2.1⟩) (fun r _ => hf r)
    (fun r _ => e.value_integrable _ (le_max_left _ _))
    (smaller_family hψ ht.2) (smaller_family hθ ht.2) rP rF).2 t (right_mem_Icc.mpr ht.1)
  have hh : localValue χ (g 0) (f 0) - localValue χ (g t) (f t) ≤
      ∫ s in (0:ℝ)..t, -localRate P A g f J χ (t-s) := by
    rw [back_eq g le_rfl, back_eq f le_rfl, back_eq g ht.1, back_eq f ht.1,
      sub_self,sub_zero] at hu
    refine hu.trans_eq (intervalIntegral.integral_congr ?_)
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have h₁ : localSlope χ (back t g) (back t f) s = localSlope χ g f (t-s) := by
      funext v
      simp only [localSlope,back_eq g hs.2,back_eq f hs.2]
    have h₂ : localOffset χ (back t g) (back t f) s = localOffset χ g f (t-s) := by
      funext v
      simp only [localOffset,back_eq g hs.2,back_eq f hs.2]
    simp only [h₁,h₂,localRate]
    ring
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (localRate P A g f J χ), sub_self,sub_zero] at hh
  linarith only [hh]

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open First Filter
open scoped ContDiff Topology

variable {n : ℕ} {hn : 1 ≤ n} {P : ℝ → Configuration n → ℝ}
  {A : ℝ → Configuration n → Configuration n} {g f : ℝ → Velocity → ℝ}
  {J : ℝ → Velocity → Velocity} {T : ℝ}

private lemma exhaust_eq (e : Evolution hn P A g f J T) (ht : 0 ≤ T)
    {b j : ℝ → ℝ} (hi : IntegrableOn b (Ioc 0 T))
    (hd : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      (∀ m, ‖localRate P A g f J (cutoff m) s‖ ≤ b s) ∧
      Tendsto (fun m => localRate P A g f J (cutoff m) s) atTop (𝓝 (j s))) :
    IntervalIntegrable j volume 0 T ∧
    ∀ t ∈ Icc 0 T, entropy (g t) (f t) - entropy (g 0) (f 0) = ∫ s in (0:ℝ)..t, j s := by
  refine ⟨(e.exhaust ht hi hd).1, fun t hu => ?_⟩
  let X (m : ℕ) := localRate P A g f J (cutoff m)
  have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right hu.2
  have hm (m : ℕ) : AEStronglyMeasurable (X m) (volume.restrict (Ioc 0 t)) := by
    have hx := (e.local_chain ht (χ := cutoff m) (fluxCutoff_nonneg _)
      (cutoff_smooth m) (cutoff_compact m)).1
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hx).mono_set hs).aestronglyMeasurable
  have hv : Tendsto (fun m => ∫ s in Ioc 0 t, X m s) atTop (𝓝 (∫ s in Ioc 0 t, j s)) :=
    tendsto_integral_of_dominated_convergence b hm (hi.mono_set hs)
      (fun m => ae_restrict_of_ae_restrict_of_subset hs (hd.mono fun s h => h.1 m))
      (ae_restrict_of_ae_restrict_of_subset hs (hd.mono fun _ h => h.2))
  rw [intervalIntegral.integral_of_le hu.1]
  have hv' := (e.local_limit t hu.1).sub (e.local_limit 0 le_rfl)
  refine tendsto_nhds_unique (hv'.congr' ?_) hv
  filter_upwards with m
  simpa only [intervalIntegral.integral_of_le hu.1, X] using
    compact_chain_eq e hu (χ := cutoff m) (fluxCutoff_nonneg _) (cutoff_smooth m) (cutoff_compact m)

variable {l L G H p M h : ℝ} {u : ℝ → Velocity → ℝ}

private lemma chain_of_estimates
    (e : Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T)
    (ht : 0 ≤ T) (b : Slice (lowerScale l L) (upperScale l L) G H (smooth h (u 0)))
    (hMajor : ∀ B : ℝ, ∃ D : ℝ, ∀ t ∈ Icc 0 T, MajorMoment B (g t) (smooth h (u t)) D)
    {C : ℝ} (hC : 0 ≤ C)
    (hfEstimate : ∀ s, 0 < s → ∀ v, ‖refFlux h u s v‖ ≤ smooth h (u s) v * C) :
    IntervalIntegrable (smoothedRate P A g u h) volume 0 T ∧
    ∀ t ∈ Icc 0 T, entropy (g t) (smooth h (u t)) - entropy (g 0) (smooth h (u 0)) =
      ∫ s in (0:ℝ)..t, smoothedRate P A g u h s := by
  obtain ⟨B,hb,hB⟩ := cutoff_bound
  obtain ⟨D,hD⟩ := hMajor B
  obtain ⟨K,_,hK⟩ := singular_bound (lt_min b.lower zero_lt_one)
    (envelopeCost (lowerScale l L) (upperScale l L)) n
  let X := majorConstant n K D
  let Y := ((2+B)*2+D) * C
  let c (s : ℝ) := ((n:ℝ) * dissipation (P s) (A s) + X) / n + Y
  have hi : IntegrableOn c (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      ((((e.scores.time.const_mul _).add intervalIntegrable_const).div_const _).add
        intervalIntegrable_const)
  refine exhaust_eq e ht hi ?_
  filter_upwards [e.scores.spatial,ae_restrict_mem measurableSet_Ioc] with s hs hu
  have w := hD s (Ioc_subset_Icc_self hu)
  have hg := e.regular.smooth s hu.1.le
  have hf := e.spatial.smooth s hu.1.le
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
    hC (hfEstimate s hu.1) hb hB w
  exact ⟨fun m => (norm_add_le _ _).trans (add_le_add (bp m) (br m)),lp.add lr⟩

/-- The exact shifted entropy increment in the smoothed system, with the
hypotheses and rate of First.Evolution.chain. The majorants are those of
SharpFirstChain, now applied to both bounds at once. -/
theorem first_chain_eq
    (e : Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T)
    (ht : 0 ≤ T) (d : Reference l L G H u) (hp : 1 < p) (hM : 0 < M)
    (ha : AllPowers u T p M) (hh : 0 < h) (hh' : h ≤ 1) (hr : (n:ℝ) * h^2 ≤ 1)
    (hw : GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) T p M) :
    IntervalIntegrable (smoothedRate P A g u h) volume 0 T ∧
    ∀ t ∈ Icc 0 T, entropy (g t) (smooth h (u t)) - entropy (g 0) (smooth h (u 0)) =
      ∫ s in (0:ℝ)..t, smoothedRate P A g u h s := by
  exact chain_of_estimates e ht (d.smoothed hh hh' 0 le_rfl)
    (e.major_moments d hp hM ha hh hh' hr hw) (C := refConstant l L G H)
    (abs_nonneg _) (fun _ hs => refFlux_norm d h hs.le)

/-- The exact increment and the power bound hold for a single choice of
representative and score, starting with the weak particle equation. -/
theorem first_chain_from_solution (hn : 1 ≤ n) (ht : 0 ≤ T) (d : Reference l L G H u)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hp : 1 < p) (hM : 0 < M) (ha : AllPowers u T p M)
    (hh : 0 < h) (hh' : h ≤ 1) (hr : (n:ℝ) * h^2 ≤ 1)
    (hw : IsWeakKacSolution P) (h₀ : P 0 =ᵐ[volume] tensorDensity (smooth h (u 0))) :
    ∃ A g, Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T ∧
      GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t)))
        (fun t => shiftScore (smooth h (u t)) (A t)) T p M ∧
      IntervalIntegrable (smoothedRate P A g u h) volume 0 T ∧
      ∀ t ∈ Icc 0 T, entropy (g t) (smooth h (u t)) - entropy (g 0) (smooth h (u 0)) =
        ∫ s in (0:ℝ)..t, smoothedRate P A g u h s := by
  obtain ⟨A,g,e,hpow⟩ := realization hn ht d hc ha hh hh' hr hw h₀
  exact ⟨A,g,e,hpow,first_chain_eq e ht d hp hM ha hh hh' hr hpow⟩

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open First
open scoped ContDiff

/-! ## Weak logarithmic derivatives at time zero

The next lemmas adapt SharpFirstJoint, SharpFirstSmoothed and
SharpFirstMajorMoment to PowerData. Unsmoothed second derivatives
are used only for positive times. Spatial regularity of the *smoothed*
initial trace follows from the kernel and PowerData.averaged. -/

variable {l L G H h : ℝ} {u : ℝ → Velocity → ℝ}

open HigherBernstein in
private lemma weak_spatial (d : PowerData l L G H u)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ)) (hh : 0 < h) (k : ℕ) :
    Spatial k (fun t => Sharp.smooth h (u t)) := by
  refine ⟨fun _ ht => smooth_contDiff (d.diff _ ht).continuous hh,fun I _ => ?_⟩
  let K := partialD I kernel
  let X (z : ℝ × Velocity) (y : Velocity) := K y * u z.1 (z.2 - h • y)
  have hK : Continuous K := (HigherBernstein.smooth kernel_smooth I).continuous
  have hk : HasCompactSupport K := Common.kernel_compact_partial I
  have hi := (hK.integrable_of_hasCompactSupport (μ := volume) hk).norm.mul_const L
  have hu : ContinuousOn (fun z => ∫ y, X z y) (Ici 0 ×ˢ univ) := by
    refine continuousOn_of_dominated (F := X) (fun z hz =>
      (Common.average_int hK hk (d.diff _ hz.1).continuous h z.2).aestronglyMeasurable) ?_ hi ?_
    · intro z hz
      filter_upwards with y
      rw [show X z y = K y * u z.1 (z.2 - h • y) from rfl,norm_mul,
        Real.norm_of_nonneg ((d.profile _ hz.1).pos _).le]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine ((d.profile _ hz.1).pointwise_bounds (d.diff _ hz.1).continuous _).2.trans ?_
      exact mul_le_of_le_one_right d.upper.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.lower.le) (sq_nonneg _)))
    · filter_upwards with y
      have hp : Continuous (fun z : ℝ × Velocity => (z.1,z.2 - h • y)) := by fun_prop
      exact continuousOn_const.mul (hc.comp hp.continuousOn (fun z hz => ⟨hz.1,mem_univ _⟩))
  refine ((continuousOn_const (c := h⁻¹ ^ I.length)).mul hu).congr ?_
  intro z hz
  exact congrFun (Common.smooth_partial (d.diff _ hz.1).continuous hh I) z.2

private lemma weak_flux_norm (d : PowerData l L G H u) (h : ℝ) {t : ℝ} (ht : 0 < t) (v : Velocity) :
    ‖refFlux h u t v‖ ≤ smooth h (u t) v * refConstant l L G H := by
  refine smooth_norm_le (d.diff t ht.le).continuous _ _ fun y _ => ?_
  rw [landauMassFlux,norm_smul,Real.norm_of_nonneg ((d.profile t ht.le).pos _).le]
  exact mul_le_mul_of_nonneg_left (((d.flux t ht).weighted_norm
    ((d.profile t ht.le).fluxWeight d.lower d.upper) _).trans (le_abs_self _))
      ((d.profile t ht.le).pos _).le

private lemma weak_flow (d : PowerData l L G H u)
    (hg : ContinuousOn (fun z : ℝ × Velocity => gradient (u z.1) z.2) (Ici 0 ×ˢ univ))
    (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0)) (hh : 0 < h) (hh' : h ≤ 1) :
    Flow (fun t => smooth h (u t)) (refFlux h u) := by
  let ρ (t : ℝ) := smooth h (u t)
  have w := d.averaged ht hg hh hh'
  refine ⟨fun _ hu => (w _ hu).diff.continuous,d.smooth_continuous_time ht h,?_,?_,?_⟩
  · intro t hs
    exact (smooth_contDiff (d.slice t hs).massFlux.continuous hh).of_le (by simp)
  · intro t hs v
    rw [refFlux,divergence_smooth (d.slice t hs).massFlux hh]
    exact smooth_density_time d.lower d.upper (fun s hs => d.profile s hs.le) (fun s hs => (d.slice s hs).regular)
      d.flux d.equation hh hh' hs v
  let M := (3*G+5*H) * (L * exp (l/3)/(l/3)) * fluxEnvelopeMass (2*(l/3))
  let C := 1 + |M| + 2 * linearScale l L G H
  let a := lowerScale l L / 3
  let K := upperScale l L * exp a / a
  let b (v : Velocity) := K * exp (-(2*a) * ‖v‖^2)
  have ha : 0 < a := div_pos (w 0 le_rfl).lower (by norm_num)
  have hC := linearScale_nonneg l L G H
  have h₁ : 1 ≤ C := by unfold C; linarith [abs_nonneg M]
  have h₂ : |M| ≤ C := by unfold C; linarith
  have h₃ : 2 * linearScale l L G H ≤ C := by unfold C; linarith [abs_nonneg M]
  have hρ (t) (hu : 0 ≤ t) (v : Velocity) : ρ t v * bracket v ≤ b v := by
    have hv := ((w t hu).profile.fluxWeight (w t hu).lower (w t hu).upper).pointwise_bound
      (w t hu).diff.continuous v
    rw [Real.norm_of_nonneg ((w t hu).profile.pos v).le] at hv
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ (bracket_ge_one _) (by decide : 2 ≠ (0:ℕ)))
      ((w t hu).profile.pos v).le).trans hv
  refine ⟨fun v => C * b v,((gaussian_integrable_velocity (show 0 < 2*a by positivity)).const_mul
    K).const_mul C,?_,?_⟩
  · intro t hu v
    have hp := ((w t hu).profile.pos v).le
    have h := (le_mul_of_one_le_right hp (bracket_ge_one v)).trans (hρ t hu v)
    rw [Real.norm_of_nonneg hp]
    exact h.trans (le_mul_of_one_le_left (hp.trans h) h₁)
  · intro t hu v
    have h₄ : 0 ≤ ρ t v * bracket v :=
      mul_nonneg ((w t hu.le).profile.pos v).le (bracket_pos _).le
    have aux (x) (hx : x ≤ C) : x * (ρ t v * bracket v) ≤ C * b v :=
      mul_le_mul hx (hρ t hu.le v) h₄ (zero_le_one.trans h₁)
    constructor
    · rw [refFlux,divergence_smooth (d.slice t hu).massFlux hh]
      refine (smoothed_rate_le d.lower d.upper (d.profile t hu.le)
        (d.diff t hu.le) (d.flux t hu) hh hh' v).trans ?_
      rw [mul_left_comm]
      exact aux _ h₃
    · have hm : ‖refFlux h u t v‖ ≤ ρ t v * |M| := weak_flux_norm d h hu v
      refine (mul_le_mul_of_nonneg_left hm (bracket_pos _).le).trans ?_
      exact (show bracket v * (ρ t v * |M|) = |M| * (ρ t v * bracket v) by ring).trans_le
        (aux _ h₂)

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open First
open scoped ContDiff

variable {n : ℕ} {hn : 1 ≤ n} {P : ℝ → Configuration n → ℝ}
  {A : ℝ → Configuration n → Configuration n} {g u : ℝ → Velocity → ℝ}
  {T p M h L J K : ℝ}

private lemma major_of_fourth
    (e : Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T)
    (hp : 1 < p)
    (hw : GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) T p M)
    {C : ℝ} (hC : ∀ t ∈ Icc 0 T, let f := smooth h (u t)
      Fourth (g t + f) (fun v => ‖phi (g t) f v‖) C) (B : ℝ) :
    ∃ D : ℝ, ∀ t ∈ Icc 0 T, MajorMoment B (g t) (smooth h (u t)) D := by
  refine ⟨8 * (C + B^4 * logFourth p M),fun t ht => ?_⟩
  have hs := e.regular.smooth t ht.1
  have ht' := e.spatial.smooth t ht.1
  have hg := (e.data t ht.1).2.1
  have hf := e.positive t ht.1
  have hm := hw.moments t ht
  obtain ⟨hi,hb⟩ := oneVelocity_power hn (e.transfer t ht.1).pair hf hp.le hm.1 hm.2
  have he : (fun v => smooth h (u t) v * (oneVelocity hn (P t) v / smooth h (u t) v)^p) =ᵐ[volume]
      (fun v => smooth h (u t) v * (g t v / smooth h (u t) v)^p) := by
    filter_upwards [e.regular.repr t ht.1] with v hv
    rw [hv]
  exact major_moment B hs ht' hg hf.pos (hC t ht) (psi_fourth hp hg hf
    (psi_smooth hs ht' hg hf.pos).continuous (hs.continuous.add ht'.continuous)
    (hi.congr he) ((integral_congr_ae he).symm.trans_le hb))

/-- The equality also holds in the weak initial class of the sharp theorem.
The exponent and power bound are uniform in the particle number. The
fourth-moment bound needed for cutoff removal can depend on h. -/
theorem exact_first_chain_of_sobolev
    (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ p ∈ Ioo (1:ℝ) 2, ∃ M > (0:ℝ),
    ∀ u, SobolevData L J K (u 0) → SobolevFlow (u 0) u →
    AllPowers u T p M ∧
    ∀ {n : ℕ} (hn : 1 ≤ n) {h : ℝ}, 0 < h → h ≤ 1 → (n:ℝ)*h^2 ≤ 1 →
    ∀ {P : ℝ → Configuration n → ℝ}, IsWeakKacSolution P →
      P 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
      ∃ A g, Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T ∧
        GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t)))
          (fun t => shiftScore (smooth h (u t)) (A t)) T p M ∧
        IntervalIntegrable (smoothedRate P A g u h) volume 0 T ∧
        ∀ t ∈ Icc 0 T, entropy (g t) (smooth h (u t)) - entropy (g 0) (smooth h (u 0)) =
          ∫ s in (0:ℝ)..t, smoothedRate P A g u h s := by
  obtain ⟨l,_,U,_,G,_,H,_,hd⟩ := power_data_of_control (SobolevData.bounds hL hJ hK)
  obtain ⟨p,hp,M,hM,hpow⟩ := powers_of_sobolev hL hJ hK hT
  obtain ⟨_,_,_,_,_,B,_,_,hm⟩ := smder_of_sobolev hL hJ hK hT
  refine ⟨p,hp,M,hM,?_⟩
  intro u hi hu
  refine ⟨(hpow u hi hu).1,?_⟩
  intro n hn h hh hh' hr P hw h₀
  have hv := hu.complete
  have hc : Continuous (u 0) :=
    hv.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  have ht (v) : ContinuousOn (fun t => u t v) (Ici 0) :=
    hv.joint.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hz =>
      ⟨hz,mem_univ _⟩
  have ha := hi.control hc hL hJ hK
  have d := hd u ha hv.trajectory hv.smooth hv.norms
  obtain ⟨σ,hσ⟩ := hv.trajectory.exists_frame
  have hgrad := hσ.gradient_continuous_of_local_norms ha hv.smooth hv.norms
  have w := d.averaged ht hgrad hh hh'
  have b := w 0 le_rfl
  obtain ⟨A,hs,he,hpower⟩ := ((hpow u hi hu).1 hn P hw).2 h hh hh' hr h₀
  obtain ⟨g,hg,hder⟩ := hm u hi hu hn hh hh' hr hw h₀
  have e : Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T := by
    refine ⟨?_,h₀,?_,hg,fun t h => (w t h).profile.toPositiveDensity,
      weak_spatial d hv.joint hh 2,weak_flow d hgrad ht hh hh'⟩
    · exact scoreLaw hn hT b.lower b.upper b.profile (b.regular.of_le (by simp)) b.flux hw h₀ hs he
    · intro t h
      exact transfer_law b.lower b.upper hn b.profile b.diff.continuous
        (w t h).profile (w t h).diff.continuous hw h₀ h
  let C (i : Fin 3) := B [] i ⟨4,by norm_num⟩
  have hC (t : ℝ) (ht : t ∈ Icc 0 T) : let f := smooth h (u t)
      Fourth (g t + f) (fun v => ‖phi (g t) f v‖) (3 * (∑ i, C i) / h^4) := by
    let f := smooth h (u t)
    have hf : ContDiff ℝ ∞ f := e.spatial.smooth t ht.1
    have h₁ := hg.smooth t ht.1
    have h₂ : ∀ v, 0 < f v := (e.positive t ht.1).pos
    have hpos := (e.data t ht.1).2.1
    have hq : Continuous (phi (g t) f) := by
      rw [← gradient_psi (h₁.differentiable (by simp)) (hf.differentiable (by simp)) hpos h₂]
      exact (Bernstein.smooth_gradient (psi_smooth h₁ hf hpos h₂)).continuous
    refine fourth_of_moments (C := C) hh (h₁.continuous.add hf.continuous) hq
      (fun v => add_nonneg (hpos v) (h₂ v).le) (fun i => ?_)
    simpa only [List.length_nil,zero_add,pow_one,HigherBernstein.nil] using
      (hder t ht).2.2 [] i ⟨4,by norm_num⟩
  exact ⟨A,g,e,hpower,chain_of_estimates e hT b (major_of_fourth e hp.1 hpower hC)
    (C := refConstant l U G H) (abs_nonneg _) (fun _ hs => weak_flux_norm d h hs)⟩

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript.Trace
open Higher HigherBernstein Bernstein Common
open Finset Metric
open scoped ContDiff InnerProductSpace

/-!
## The short-distance estimate for trace data (Sections 10 and 13)

The original proof of the marginal rate passes to weak initial data
after discarding the action. We need the bound before this limit.
Here we specialize the Sample arguments of SharpDifferenceJet through
SharpDifferenceBudget to TraceSample. Only the moment input changes.
The interpolation and pair estimates are those of the original library.
-/

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}
variable {j k : ℕ} {U V : TraceSample l L G H c Q → Velocity → ℝ}
variable {X R E N D K t : ℝ} {r : ℕ}

open Difference hiding Jet weighted weighted_fourth adjusted shrink log_jet
  score_jet score_pointwise root_lipschitz control sample_fourth sample_energy sample_bound

structure Jet (j : ℕ) (U : TraceSample l L G H c Q → Velocity → ℝ) : Prop where
  reg : ∀ x, ContDiff ℝ ∞ (U x)
  val : TraceSample.family l L G H c Q j (fun y => U y.1 y.2)
  der : ∀ i, TraceSample.family l L G H c Q (j+1) (fun y => partialD [i] (U y.1) y.2)

theorem Jet.mul (hu : Jet j U) (hv : Jet k V) :
    Jet (j+k) (fun x v => U x v * V x v) := by
  have ha := TraceSample.calculus l L G H c Q
  refine ⟨fun x => (hu.reg x).mul (hv.reg x),ha.mul hu.val hv.val,fun i => ?_⟩
  have he (x : TraceSample l L G H c Q) (v : Velocity) :
      partialD [i] (fun z => U x z * V x z) v =
      partialD [i] (U x) v * V x v + U x v * partialD [i] (V x) v :=
    D_mul ((hu.reg x).differentiable (by simp)) ((hv.reg x).differentiable (by simp)) _ _
  simp only [he]
  exact ha.add (ha.weaken (by omega) (ha.mul (hu.der i) hv.val))
    (ha.weaken (by omega) (ha.mul hu.val (hv.der i)))

theorem Jet.power (hu : Jet j U) (hq : 0 < q) :
    Jet (j*q) (fun x v => U x v ^ q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hz : q = 0
    · simpa [hz] using hu
    simp only [Nat.mul_succ,pow_succ]
    exact (ih (by omega)).mul hu

theorem shrink {F : TraceSample.Points l L G H c Q → ℝ}
    (hF : TraceSample.family l L G H c Q j F) {a : ℝ} (ha : |a| ≤ 1) :
    TraceSample.family l L G H c Q j (fun y => a * F y) := by
  intro r hr
  obtain ⟨C,hC,hc⟩ := hF r hr
  refine ⟨C,hC,fun x => ?_⟩
  simp only [mul_left_comm (x.now.h ^ j) a]
  refine (hc x).smaller x.sum_smooth.continuous.measurable (fun v => (x.positive v).le)
    (zero_lt_one.trans hr) (measurable_const.mul (hc x).meas) (fun v => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

def weighted (j : ℕ) (U : TraceSample l L G H c Q → Velocity → ℝ)
    (x : TraceSample l L G H c Q) (v : Velocity) :=
  root x.sum 1 v * (x.now.h^j * U x v)

theorem weighted_fourth (hU : TraceSample.family l L G H c Q j (fun y => U y.1 y.2)) :
    ∃ A > (0:ℝ), ∀ x, L4 (weighted j U x) A := by
  obtain ⟨A,hA,ha⟩ := hU 4 (by norm_num)
  refine ⟨A,hA,fun x => ?_⟩
  have he (v : Velocity) : ‖weighted j U x v‖^4 = |x.now.h^j * U x v|^(4:ℝ) * x.sum v := by
    rw [weighted,norm_mul,Real.norm_eq_abs,abs_of_pos (root_pos _ _ _),mul_pow,
      root_fourth x.positive,Real.norm_eq_abs,mul_comm,Real.rpow_ofNat]
  simp only [L4,he]
  exact ⟨(ha x).int,(ha x).bound⟩

def adjusted (U : TraceSample l L G H c Q → Velocity → ℝ) (i : Fin 3)
    (x : TraceSample l L G H c Q) (v : Velocity) :=
  (1/4) * (partialD [i] (logDensity x.sum) v * U x v) + partialD [i] (U x) v

theorem Jet.adjusted_family (hu : Jet j U) (hl : 0 < l) (hL : 0 < L) (hc : 0 < c)
    (hQ : 0 < Q) (i : Fin 3) :
    TraceSample.family l L G H c Q (j+1) (fun y => adjusted U i y.1 y.2) := by
  have ht := TraceSample.calculus l L G H c Q
  have hd := ht.mul (TraceSample.logarithm hl hL G H hc hQ [i] (by simp)) hu.val
  apply ht.add _ (hu.der i)
  exact shrink (ht.weaken (by simp [Nat.add_comm]) hd) (by norm_num : |(1:ℝ)/4| ≤ 1)

theorem Jet.weighted_deriv (hu : Jet j U) (i : Fin 3) (x : TraceSample l L G H c Q) :
    partialD [i] (weighted (j+1) U x) = weighted (j+1) (adjusted U i) x := by
  have hr := (root_smooth x.sum_smooth x.positive 1).differentiable (by simp)
  have hd := (hu.reg x).differentiable (by simp)
  have hk : Differentiable ℝ (fun _ : Velocity => x.now.h^(j+1)) := by fun_prop
  have he (v : Velocity) : D (basis i) (fun _ => x.now.h^(j+1)) v = 0 := by simp [D]
  have ht := root_deriv x.sum_smooth x.positive 1 i
  simp only [HigherBernstein.cons,nil] at ht
  funext v
  unfold weighted adjusted
  rw [HigherBernstein.cons,nil,D_mul hr (hk.fun_mul hd),ht,
    D_mul hk hd,he]
  simp only [HigherBernstein.cons,nil,Nat.cast_one]
  ring

theorem Jet.sup (hu : Jet j U) (hl : 0 < l) (hL : 0 < L) (hc : 0 < c) (hQ : 0 < Q) :
    ∃ C > (0:ℝ), ∀ x v, |weighted (j+1) U x v| ≤ C := by
  obtain ⟨A,_,ha⟩ := weighted_fourth (U := U)
    ((TraceSample.calculus l L G H c Q).weaken (Nat.le_succ j) hu.val)
  choose R _ hR using fun i => weighted_fourth (U := adjusted U i)
    (hu.adjusted_family hl hL hc hQ i)
  obtain ⟨C,hC,hc'⟩ := fourth_sup A R
  refine ⟨C,hC,fun x => hc' _ ?_ (ha x) (fun i => ?_)⟩
  · exact ((root_smooth x.sum_smooth x.positive 1).mul
      (contDiff_const.mul (hu.reg x))).of_le (by simp)
  rw [hu.weighted_deriv]
  exact hR i x

theorem Jet.pointwise (hu : Jet j U) (hl : 0 < l) (hL : 0 < L) (hc : 0 < c)
    (hQ : 0 < Q) (hq : 0 < q) :
    ∃ C ≥ (1:ℝ), ∀ (x : TraceSample l L G H c Q) (X : ℝ), 1 ≤ X → x.now.h⁻¹ ≤ X^q →
      ∀ v, root x.sum q v * (x.now.h^j * |U x v|) ≤ C * X := by
  obtain ⟨C,hC,ha⟩ := (hu.power hq).sup hl hL hc hQ
  refine ⟨1+C,by linarith,fun x X hX hx v => ?_⟩
  have hp := x.now.small
  have hr := root_pos x.sum q v
  have hb := ha x v
  rw [weighted,abs_mul,abs_of_pos (root_pos _ _ _),abs_mul,abs_of_pos (pow_pos hp _),
    abs_pow,pow_succ,pow_mul] at hb
  have hX' := zero_lt_one.trans_le hX
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hq.ne').mp
  rw [mul_pow,mul_pow,mul_pow,root_pow _ hq]
  refine le_trans (b := C * x.now.h⁻¹) ?_ (mul_le_mul ?_ hx (by positivity) (by positivity))
  · rw [← div_eq_mul_inv,le_div_iff₀ hp]
    exact (by ring : root x.sum 1 v * ((x.now.h ^ j) ^ q * |U x v| ^ q) * x.now.h =
      root x.sum 1 v * ((x.now.h ^ j) ^ q * x.now.h * |U x v| ^ q)).trans_le hb
  exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) hq.ne')

theorem log_jet (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (i : Fin 3) :
    Jet 1 (fun x : TraceSample l L G H c Q => partialD [i] (logDensity x.sum)) := by
  refine ⟨fun x => ?_,TraceSample.logarithm hl hL G H hc hQ [i] (by simp),fun k => ?_⟩
  · exact HigherBernstein.smooth (x.sum_smooth.log fun v => (x.positive v).ne') _
  exact TraceSample.logarithm hl hL G H hc hQ [k,i] (by simp)

theorem score_jet (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (I : Word) (i : Fin 3) :
    Jet (I.length+1) (fun x : TraceSample l L G H c Q =>
      partialD I (fun z => First.phi x.g (x.now.f 0) z i)) := by
  refine ⟨fun x => ?_,TraceSample.relative_score hl hL G H hc hQ I i,fun k => ?_⟩
  · exact HigherBernstein.smooth (component
      (Balance.phi_cont x.smooth (x.now.smooth 0) x.nonneg (x.now.pos 0)) i) I
  exact TraceSample.relative_score hl hL G H hc hQ (k::I) i

theorem score_pointwise (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (hq : 0 < q) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (x : TraceSample l L G H c Q) (X : ℝ), 1 ≤ X → x.now.h⁻¹ ≤ X^q →
      ∀ v (I : Word), I.length = m → ∀ i : Fin 3,
        |partialD I (fun z => First.phi x.g (x.now.f 0) z i) v| ≤
          C * X / x.now.h^(m+1) / root x.sum q v := by
  choose D _ hd using fun p : (Fin m → Fin 3) × Fin 3 =>
    (score_jet hl hL G H hc hQ (List.ofFn p.1) p.2).pointwise hl hL hc hQ hq
  obtain ⟨C,hC⟩ := (Set.finite_range D).bddAbove
  refine ⟨max 1 C,le_max_left _ _,fun x X hX hx v I hi i => ?_⟩
  subst m
  have hp := x.now.small
  have hb := hd (I.get,i) x X hX hx v
  simp only [List.ofFn_get] at hb
  rw [le_div_iff₀ (root_pos _ _ _),le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((hC (Set.mem_range_self (I.get,i))).trans (le_max_right 1 C)) (zero_le_one.trans hX))
  rw [mul_right_comm,mul_comm _ (root x.sum q v),mul_comm _ (x.now.h^(I.length+1))]
  exact hb

theorem root_lipschitz (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (hq : 0 < q) :
    ∃ C ≥ (1:ℝ), ∀ (x : TraceSample l L G H c Q) (X : ℝ), 1 ≤ X → x.now.h⁻¹ ≤ X^q →
      ∀ v w, |root x.sum q v - root x.sum q w| ≤ C * X / x.now.h * ‖v-w‖ := by
  choose D _ hd using fun i => (log_jet hl hL G H hc hQ i).pointwise hl hL hc hQ hq
  obtain ⟨A,hA⟩ := (Set.finite_range D).bddAbove
  let B := max 1 A
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨3*B,by linarith,fun x X hX hx v w => ?_⟩
  have hp := x.now.small
  have hX' := zero_lt_one.trans_le hX
  have hB' := zero_lt_one.trans_le hB
  have hr (z : Velocity) (_ : z ∈ Set.univ) : ‖fderiv ℝ (root x.sum q) z‖ ≤ 3*B*X/x.now.h := by
    rw [mul_assoc, mul_div_assoc]
    apply operator_bound (by positivity)
    intro i
    change |partialD [i] (root x.sum q) z| ≤ _
    rw [root_deriv x.sum_smooth x.positive,abs_mul,abs_of_pos (root_pos _ _ _),abs_div,
      abs_of_pos (by positivity : 0 < 4*(q:ℝ))]
    have ht : (1:ℝ) ≤ q := by exact_mod_cast hq
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_self (abs_nonneg _) (by linarith : (1:ℝ) ≤ 4*q)) (root_pos _ _ _).le)
    rw [le_div_iff₀ hp,mul_assoc,mul_comm _ x.now.h]
    have ha := hd i x X hX hx z
    rw [pow_one] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right
      ((hA (Set.mem_range_self i)).trans (le_max_right 1 A)) hX'.le)
  have hu := (root_smooth x.sum_smooth x.positive q).differentiable (by simp)
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hu z) hr (Set.mem_univ w) (Set.mem_univ v)

theorem control (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (hq : 0 < q) :
    ∃ C ≥ (1:ℝ), ∀ (x : TraceSample l L G H c Q) (X : ℝ), 1 ≤ X → x.now.h⁻¹ ≤ X^q →
      Control x.sum (First.phi x.g (x.now.f 0)) q x.now.h X C := by
  obtain ⟨A,hA,ha⟩ := root_lipschitz hl hL G H hc hQ hq
  obtain ⟨B,hB,hb⟩ := score_pointwise hl hL G H hc hQ hq 0
  obtain ⟨D,hD,hd⟩ := score_pointwise hl hL G H hc hQ hq 1
  obtain ⟨E,hE,he⟩ := score_pointwise hl hL G H hc hQ hq q
  let C := A + 3*B + D + E
  refine ⟨C,by dsimp [C]; linarith,fun x X hX hx =>
    ⟨x.sum_smooth,x.positive,Balance.phi_cont x.smooth (x.now.smooth 0) x.nonneg (x.now.pos 0),
      fun v w => ?_,fun v => ?_,fun v i j => ?_,fun v I hI i => ?_⟩⟩
  all_goals
    have hp := x.now.small
    have hr := root_pos x.sum q v
    have hX' := zero_lt_one.trans_le hX
  · exact (ha x X hX hx v w).trans (by gcongr; unfold C; linarith)
  · have ht : ∀ i, |First.phi x.g (x.now.f 0) v i| ≤ B * X / x.now.h / root x.sum q v :=
      fun i => by simpa only [nil,zero_add,pow_one] using hb x X hX hx v [] rfl i
    refine (components ht).trans ?_
    rw [← mul_div_assoc,← mul_div_assoc,← mul_assoc]
    gcongr
    unfold C
    linarith
  · refine (hd x X hX hx v [j] rfl i).trans ?_
    gcongr
    unfold C
    linarith
  exact (he x X hX hx v I hI i).trans (by gcongr; unfold C; linarith)

theorem sample_fourth (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c) (hQ : 0 < Q) :
    ∃ A ≥ (0:ℝ), ∀ x : TraceSample l L G H c Q,
      First.Fourth x.sum (fun v => ‖First.phi x.g (x.now.f 0) v‖) (A/x.now.h^4) := by
  choose B hB hb using fun i =>
    TraceSample.relative_score hl hL G H hc hQ [] i (4:ℝ) (by norm_num)
  refine ⟨3 * ∑ i, B i,mul_nonneg (by norm_num) (sum_nonneg fun i _ => (hB i).le),
    fun x => ?_⟩
  have ht := Balance.phi_cont x.smooth (x.now.smooth 0) x.nonneg (x.now.pos 0)
  apply First.fourth_of_moments x.now.small x.sum_smooth.continuous ht.continuous
    (fun z => (x.positive z).le)
  intro i
  simpa only [nil,List.length_nil,zero_add,pow_one] using hb i x

theorem sample_energy {x : TraceSample l L G H c Q} (hc : 0 < c) (hQ : 0 < Q)
    (hA : 0 ≤ A) (ha : First.Fourth x.sum (fun v => ‖First.phi x.g (x.now.f 0) v‖) (A/x.now.h^4))
    (a : Scale q N x.now.h X C) (b : Control x.sum (First.phi x.g (x.now.f 0)) q x.now.h X C)
    (hD : 0 < D) :
    Energy x.sum (majorant x.sum (First.phi x.g (x.now.f 0)) q (radius x.now.h X) N C D)
      ((radius x.now.h X)⁻¹^2 * (majorCost c Q C D (Difference.scoreCost c Q A q) q *
        allowance X N (Cross.firstAction x.g (x.now.f 0)))) := by
  have he := score_energy a b x.tail hc hQ hA ha
  have hp := Cross.firstAction_nonneg x.nonneg (x.now.pos 0)
  exact major_energy a b x.tail hc hQ.le hD he (allowance_le a hp)

open DualFlux

theorem sample_bound {x : TraceSample l L G H c Q} (hc : 0 < c) (hQ : 0 < Q)
    (hA : 0 ≤ A) (ha : First.Fourth x.sum (fun v => ‖First.phi x.g (x.now.f 0) v‖) (A/x.now.h^4))
    (hn : 0 < n) (hx : x.now.h = smoothingRadius n η)
    (a : Scale q n x.now.h (factor n η) C)
    (b : Control x.sum (First.phi x.g (x.now.f 0)) q x.now.h (factor n η) C)
    (hD : 0 < D) (hi : Interpolation q D) (hr : 0 < r) (ht : 0 < t)
    (hrt : r ≤ 2*t) (hη : η < 1/(100*t))
    (hK : majorCost c Q C D (Difference.scoreCost c Q A q) q ≤ K^2) :
    ∃ W, DifferenceBound n r (x.now.f 0) x.g (First.phi x.g (x.now.f 0)) W
      (Balance.budget n K (Cross.firstAction x.g (x.now.f 0))) := by
  have hu := sample_energy hc hQ hA ha a b hD
  refine ⟨_,hu.meas,hu.pos,all_pairs a b hD hi,hu.int,
    (mul_le_mul_of_nonneg_left hu.bound (shortScale_pos hn r).le).trans ?_⟩
  rw [hx]
  exact allowance_budget hn (Cross.firstAction_nonneg x.nonneg (x.now.pos 0))
    (majorCost_nonneg hQ.le (scoreCost_pos hQ hA c q).le _ _ _ _) hK hr ht hrt hη

theorem sample_eighth (hl : 0 < l) (hL : 0 < L) (hc : 0 < c) (hQ : 0 < Q)
    (x : TraceSample l L G H c Q) :
    Integrable (fun v => ‖First.phi x.g (x.now.f 0) v‖^8 * x.sum v) := by
  let φ := First.phi x.g (x.now.f 0)
  have hi (i : Fin 3) : Integrable (fun v => (φ v i)^8 * x.sum v) := by
    obtain ⟨C,_,ha⟩ := TraceSample.relative_score hl hL G H hc hQ [] i (8:ℝ) (by norm_num)
    have hm : Common.Moment x.sum (fun v => x.now.h^1 * φ v i) 8 C := by
      simpa only [HigherBernstein.nil,List.length_nil,zero_add] using ha x
    have hu := (hm.unscale x.now.small (by norm_num) (fun v => (x.positive v).le)).1
    simpa only [show (8:ℝ) = ↑(8:ℕ) by norm_num,Real.rpow_natCast,
      Even.pow_abs (by decide : Even 8)] using hu
  have hφ := (Balance.phi_cont x.smooth (x.now.smooth 0) x.nonneg (x.now.pos 0)).continuous
  have hj := (integrable_finset_sum univ fun i _ => hi i).const_mul (27:ℝ)
  refine hj.mono' ((hφ.norm.pow 8).mul x.sum_smooth.continuous).aestronglyMeasurable ?_
  filter_upwards with v
  have hp := x.positive v
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖φ v‖^8 * x.sum v),← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Balance.eighth_coordinate _) hp.le

def Differences (l L G H c Q η K : ℝ) (r n₀ : ℕ) : Prop :=
  ∀ {n : ℕ}, 0 < n → n₀ ≤ n → ∀ x : TraceSample l L G H c Q,
    x.now.h = smoothingRadius n η →
    ∃ W, DifferenceBound n r (x.now.f 0) x.g (First.phi x.g (x.now.f 0)) W
      (Balance.budget n K (Cross.firstAction x.g (x.now.f 0)))

theorem differences (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c) (hQ : 0 < Q)
    (hr : 0 < r) (ht : 0 < t) (hrt : r ≤ 2*t)
    (hη : 0 < η) (he : η ≤ 1/2) (he' : η < 1/(100*t)) :
    ∃ K ≥ (1:ℝ), ∃ n₀, Differences l L G H c Q η K r n₀ := by
  obtain ⟨q,hq,hq'⟩ := pick_order hη
  have hp : 0 < q := by omega
  obtain ⟨C,hC,hc'⟩ := control hl hL G H hc hQ hp
  obtain ⟨n₀,hn₀⟩ := pick_scale hη he hq hq' hC
  obtain ⟨A,hA,ha⟩ := sample_fourth hl hL G H hc hQ
  obtain ⟨D,hD,hi⟩ := local_difference hp
  let Z := majorCost c Q C D (Difference.scoreCost c Q A q) q
  have hz : 0 ≤ Z := majorCost_nonneg hQ.le (scoreCost_pos hQ hA c q).le _ _ _ _
  have hk : Z ≤ (1+Z)^2 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by decide))
  refine ⟨1+Z,by linarith,n₀,?_⟩
  intro n hn hm x hx
  have a : Scale q n x.now.h (factor n η) C := by rw [hx]; exact hn₀ n hn hm
  have b := hc' x _ a.growth a.inv_power
  exact sample_bound hc hQ hA (ha x) hn hx a b hD hi hr ht hrt he' hk

end FengWangKac.Sharp.Manuscript.Trace

namespace FengWangKac.Sharp.Manuscript
open First Cross
open Higher HigherBernstein Bernstein
open scoped ContDiff InnerProductSpace

variable {n : ℕ} {hn : 1 ≤ n} {P : ℝ → Configuration n → ℝ}
  {A : ℝ → Configuration n → Configuration n} {g f : ℝ → Velocity → ℝ}
  {J : ℝ → Velocity → Velocity} {T : ℝ}

/-- Joint continuity, using the constant extension for negative times. -/
private lemma spatial_gradient {ψ : ℝ → Velocity → ℝ} (h : Spatial 2 ψ) :
    Continuous (fun z : ℝ × Velocity => gradient (ψ (max 0 z.1)) z.2) := by
  have he : (fun z : ℝ × Velocity => gradient (ψ (max 0 z.1)) z.2) = fun z =>
      ∑ i, partialD [i] (ψ (max 0 z.1)) z.2 • basis i := by
    funext z
    simp only [cons,nil,← gradient_inner,OrderedInitial.expansion]
  rw [he]
  refine continuous_finset_sum _ fun i _ => Continuous.smul ?_ continuous_const
  exact (h.cont [i] (by simp)).comp_continuous
    (show Continuous (fun z : ℝ × Velocity => (max 0 z.1,z.2)) by fun_prop)
    (fun _ => ⟨mem_Ici.mpr (le_max_left _ _),mem_univ _⟩)

/-- Time measurability of the actual anisotropic action of the marginal. -/
theorem measurable_action (e : Evolution hn P A g f J T) :
    AEStronglyMeasurable (fun t => firstAction (g t) (f t)) (volume.restrict (Ioc 0 T)) := by
  have hg := spatial_of_regular e.regular 2
  have hp := (spatial_tests hg e.spatial (fun t ht => (e.data t ht).2.1)
    (fun t ht => (e.positive t ht).pos) (contDiff_const (c := (1:ℝ)))).1
  have hs : Spatial 2 (fun t => psi (g t) (f t)) := hp.congr fun _ _ _ => by
    simp only [localSlope,one_mul,psi]
  let φ (z : ℝ × Velocity) := phi (g (max 0 z.1)) (f (max 0 z.1)) z.2
  have hc : Continuous φ := by
    refine (spatial_gradient hs).congr fun z => ?_
    have ht := le_max_left (0:ℝ) z.1
    exact congrFun (gradient_psi (hg.diff _ ht) (e.spatial.diff _ ht)
      (e.data _ ht).2.1 (e.positive _ ht).pos) z.2
  let s (z : ℝ × Velocity) := g (max 0 z.1) z.2 + f (max 0 z.1) z.2
  have hv : Continuous s := (hg.add e.spatial).joint.comp_continuous
    (show Continuous (fun z : ℝ × Velocity => (max 0 z.1,z.2)) by fun_prop)
    (fun _ => ⟨mem_Ici.mpr (le_max_left _ _),mem_univ _⟩)
  have hw : Measurable (fun z : ℝ × Velocity => FengWangKac.weight z.2) := by
    unfold FengWangKac.weight bracket
    fun_prop
  have hm : Measurable (fun z : ℝ × Velocity => metricSq z.2 (φ z) * s z) :=
    (hw.mul ((hc.norm.measurable.pow_const 2).add
      ((Continuum.continuous_cross continuous_snd hc).norm.measurable.pow_const 2))).mul hv.measurable
  refine (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [firstAction,DualFlux.cost,φ,s,max_eq_right ht.1.le]

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open First

/-- Retain half the coercivity in the integral comparison. In particular
integrability of the action is a conclusion, not an additional assumption. -/
theorem comparison_with_action {n : ℕ} {T c B M : ℝ} {E Z D j : ℝ → ℝ}
    (hn : 1 ≤ n) (ht : 0 ≤ T) (hc : 0 < c) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hi : IntervalIntegrable j volume 0 T) (hd : IntervalIntegrable D volume 0 T)
    (hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] D)
    (hl : (∫ s in (0:ℝ)..T, D s) ≤ M)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (he : ∀ t ∈ Icc 0 T, E t ≤ ∫ s in (0:ℝ)..t, j s)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ Z t)
    (hz' : AEStronglyMeasurable Z (volume.restrict (Ioc 0 T)))
    (hj : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      j s ≤ -c * Z s + B * √(E s) * √(Z s) +
        B/n * (1+√(D s)) * (√(Z s) + 1/(n:ℝ)^2)) :
    let C := growth (c/2) B
    IntervalIntegrable Z volume 0 T ∧
    ∀ t ∈ Icc 0 T, E t + c/2 * (∫ s in (0:ℝ)..t, Z s) ≤
       C * (T + M) * exp (C * T) / (n:ℝ)^2 := by
  intro C
  let W (s) := c/2 * Z s
  let b (s) := C / (n:ℝ)^2 * (1+D s)
  have hC : 0 ≤ C := growth_nonneg (half_pos hc) hb
  have hW (s) (hs : s ∈ Icc 0 T) : 0 ≤ W s := mul_nonneg (half_pos hc).le (hz s hs)
  have hstep : ∀ᵐ s ∂volume.restrict (Ioc 0 T), j s + W s ≤ C * E s + b s := by
    filter_upwards [hj,hnn,ae_restrict_mem measurableSet_Ioc] with s hs hds ht'
    have h := absorb (L := √(Z s)) (half_pos hc) hb (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (hE s (Ioc_subset_Icc_self ht')) hds
    rw [Real.sq_sqrt (hz s (Ioc_subset_Icc_self ht'))] at h
    unfold W b
    unfold C
    linarith only [h,hs]
  have hu : ∀ᵐ s ∂volume.restrict (Ioc 0 T), j s ≤ C * E s + b s := by
    filter_upwards [hstep,ae_restrict_mem measurableSet_Ioc] with s hs ht'
    exact (le_add_of_nonneg_right (hW s (Ioc_subset_Icc_self ht'))).trans hs
  let K := C * (T + M) * exp (C * T) / (n:ℝ)^2
  have hbd := comparison (N := n) ht hC hm hi hd hnn hl hE he hu
  have ib : IntervalIntegrable b volume 0 T :=
    ((intervalIntegrable_const (c := (1:ℝ))).add hd).const_mul _
  have iw : IntervalIntegrable W volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have ia := ((intervalIntegrable_const (c := C*K)).add ib).sub hi
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp ia).mono'
      (aestronglyMeasurable_const.mul hz') ?_
    filter_upwards [hstep,ae_restrict_mem measurableSet_Ioc] with s hs ht'
    rw [Real.norm_of_nonneg (hW s (Ioc_subset_Icc_self ht'))]
    have hK : C * E s ≤ C*K := mul_le_mul_of_nonneg_left (hbd s (Ioc_subset_Icc_self ht')) hC
    exact le_sub_iff_add_le'.mpr (hs.trans (add_le_add_right hK _))
  have iz : IntervalIntegrable Z volume 0 T := by
    have hh : (fun s => W s / (c/2)) = Z := by
      funext s
      exact mul_div_cancel_left₀ _ (half_pos hc).ne'
    exact hh ▸ iw.div_const (c/2)
  let F (t : ℝ) := E t + ∫ s in (0:ℝ)..t, W s
  have hF (s) (hs : s ∈ Icc 0 T) : E s ≤ F s :=
    le_add_of_nonneg_right (intervalIntegral.integral_nonneg hs.1 fun u hu =>
      hW u ⟨hu.1,hu.2.trans hs.2⟩)
  have hsub (t) (h : t ∈ Icc 0 T) : uIcc (0:ℝ) t ⊆ uIcc 0 T := by
    rw [uIcc_of_le h.1,uIcc_of_le ht]
    exact Icc_subset_Icc_right h.2
  have he' (t) (h : t ∈ Icc 0 T) : F t ≤ ∫ s in (0:ℝ)..t, j s + W s := by
    rw [intervalIntegral.integral_add (hi.mono_set (hsub t h)) (iw.mono_set (hsub t h))]
    exact add_le_add_right (he t h) _
  have hstep' : ∀ᵐ s ∂volume.restrict (Ioc 0 T), j s + W s ≤ C * F s + b s := by
    filter_upwards [hstep,ae_restrict_mem measurableSet_Ioc] with s hs ht'
    exact hs.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (hF s (Ioc_subset_Icc_self ht')) hC) _)
  refine ⟨iz,fun t h => ?_⟩
  have hr := comparison (N := n) ht hC hm (hi.add iw) hd hnn hl
    (fun t h => (hE t h).trans (hF t h)) he' hstep' t h
  simpa only [F,W,intervalIntegral.integral_const_mul] using hr

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open First Cross DualFlux Balance
open scoped ContDiff InnerProductSpace

variable {N r n₀ : ℕ} {hn : 1 ≤ N} {l L G H p M K d a b h T t η : ℝ}
  {u g : ℝ → Velocity → ℝ} {P : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N}

private theorem choose_explicit_moment (hp : 1 < p) (hp' : p ≤ 2) :
    ∃ t > (0:ℝ), ∃ r : ℕ, 0 < r ∧ 2-p + (r:ℝ)⁻¹ ≤ 1 ∧ r ≤ 2*t ∧
      (p-1)/200 ≤ 1/2 ∧ (p-1)/200 < 1/(100*t) := by
  let t := (p-1)⁻¹
  have hd := sub_pos.mpr hp
  have ht : 0 < t := inv_pos.mpr hd
  have hu : 1 ≤ t := (one_le_inv₀ hd).mpr (by linarith)
  have hr : 0 < ⌈t⌉₊ := Nat.ceil_pos.mpr ht
  have hη : (p-1)/200 = 1/(200*t) := by
    unfold t
    rw [one_div,mul_inv,inv_inv,div_eq_mul_inv,mul_comm]
  refine ⟨t,ht,⌈t⌉₊,hr,?_,?_,?_,?_⟩
  · have h := one_div_le_one_div_of_le ht (Nat.le_ceil t)
    rw [one_div,one_div,show t⁻¹ = p-1 from inv_inv _] at h
    linarith
  · linarith [Nat.ceil_lt_add_one ht.le]
  · rw [hη]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [hη]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The fixed-count differentiability and tail inputs are common to the
exact identity and the large-count rate estimate. -/
private lemma sample_test_data
    (e : Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T)
    (d₀ : PowerData l L G H u) (hc₀ : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hp : 1 < p) (hM : 0 < M) (ha : AllPowers u T p M)
    (hh : 0 < h) (hh' : h ≤ 1) (hr : (N:ℝ) * h^2 ≤ 1) :
    (∀ t ∈ Icc 0 T,
      ∃ x : Common.TraceSample (lowerScale l L) (upperScale l L) G H (commonExponent l L p)
        (commonTail l L M), x.now.h = h ∧ x.now.f 0 = smooth h (u t) ∧ x.g = g t) ∧
    (∀ t ∈ Icc 0 T,
      Common.Tail (g t + smooth h (u t)) (commonExponent l L p) (commonTail l L M) ∧
      Tests (P t) (g t) (smooth h (u t))) := by
  obtain ⟨hl,hL,hc,hQ⟩ := common_constants d₀.lower d₀.upper hp hM
  obtain ⟨g',hg',hpath⟩ := Common.trace_samples d₀ hc₀ hn hh hh' hr hp ha e.scores.weak e.initial
  have sample (t) (ht : t ∈ Icc 0 T) :
      ∃ x : Common.TraceSample (lowerScale l L) (upperScale l L) G H (commonExponent l L p)
        (commonTail l L M), x.now.h = h ∧ x.now.f 0 = smooth h (u t) ∧ x.g = g t := by
    obtain ⟨x,hx,hy,hz⟩ := hpath t ht
    exact ⟨x,hx,hy,hz.trans (Measure.eq_of_ae_eq
      ((hg'.repr t ht.1).trans (e.regular.repr t ht.1).symm)
      (hg'.smooth t ht.1).continuous (e.regular.smooth t ht.1).continuous)⟩
  have data (t) (ht : t ∈ Icc 0 T) :
      Common.Tail (g t + smooth h (u t)) (commonExponent l L p) (commonTail l L M) ∧
      Tests (P t) (g t) (smooth h (u t)) := by
    obtain ⟨x,_,hx,hy⟩ := sample t ht
    have hm : Common.Tail (g t + smooth h (u t)) (commonExponent l L p) (commonTail l L M) := by
      rw [← hy,← hx]
      exact x.tail
    refine ⟨hm,tests hn (e.transfer t ht.1).pair (e.positive t ht.1) (e.spatial.smooth t ht.1)
      (e.regular.repr t ht.1) (e.regular.smooth t ht.1) (e.data t ht.1).2.1 hc hm ?_⟩
    rw [← hy,← hx]
    exact Trace.sample_eighth hl hL hc hQ x
  exact ⟨sample,data⟩

/-- The instantaneous inequality with the specified action in place of
the existential variable of Balance.pointwise. -/
private lemma flux_with_action
    (e : Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T)
    (d₀ : PowerData l L G H u) (hc₀ : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (z : Slice (lowerScale l L) (upperScale l L) (2*G) (curvatureScale G H) (smooth h (u 0)))
    (hp : 1 < p) (hp' : p ≤ 2) (hM : 0 < M) (ha : AllPowers u T p M)
    (hh : 0 < h) (hh' : h ≤ 1) (hr : (N:ℝ) * h^2 ≤ 1)
    (hw : GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) T p M)
    (ho : 0 < r) (ho' : 2-p + (r:ℝ)⁻¹ ≤ 1) (hs : 8*(8*(r:ℝ)+4) ≤ ↑(N/3))
    (hsize : n₀ ≤ N) (heq : h = smoothingRadius N η)
    (sep : Separation l L G p M a b d) (hK : 1 ≤ K)
    (hdiff : Trace.Differences (lowerScale l L) (upperScale l L) G H
      (commonExponent l L p) (commonTail l L M) η K r n₀) :
    let B := trajectoryCost l L G H p M K d r
    let f := fun t => smooth h (u t)
    let Z := fun t => firstAction (g t) (f t)
    (∀ t ∈ Icc 0 T,
      Integrable (fun v => cost (phi (g t) (f t)) v * (g t v + f t v))) ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      smoothedRate P A g u h t ≤ -(a/4)*Z t +
        B * √(entropy (g t) (f t)) * √(Z t) +
        B/N * (1+√(loss (P t) (f t) (shiftScore (f t) (A t)) p)) *
          (√(Z t) + 1/(N:ℝ)^2) := by
  obtain ⟨hl,hL,hc,hQ⟩ := common_constants d₀.lower d₀.upper hp hM
  obtain ⟨sample,data⟩ := sample_test_data e d₀ hc₀ hp hM ha hh hh' hr
  refine ⟨fun t ht => (data t ht).2.obs.cost_int,?_⟩
  have hz := z.regular.of_le (by simp : (1 : WithTop ℕ∞) ≤ 1+1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,e.scores.spatial,hw.spatial] with t ht hA hd
  have ht' := Ioc_subset_Icc_self ht
  have y := d₀.smoothed hh hh' t ht.1
  have hf := e.spatial.smooth t ht'.1
  have hg := e.regular.smooth t ht'.1
  have he := e.regular.repr t ht'.1
  obtain ⟨ig,hg',_⟩ := e.data t ht'.1
  have w := e.transfer t ht'.1
  obtain ⟨hm,j⟩ := data t ht'
  have hu := uniform_hardy hl hL z.profile hz z.flux hn e.scores.weak e.initial ht'.1 he
    hg ig hg' y.profile hf y.flux
  have hv := uniform_particle hl hL z.profile hz z.flux hn e.scores.weak e.initial ht'.1
  have hb := Skew.bracket_small_power (by decide : 2 ≤ 8) ig hg' j.velocity
  have hfr := frame_exists y w hA.1 ⟨_,sqrt_nonneg _,hv⟩ hn he hb hp hp' ho ho' hs
    (hw.moments t ht') hd
  obtain ⟨R,k⟩ := hfr
  obtain ⟨x,hx,hy,hxg⟩ := sample t ht'
  obtain ⟨W,hW⟩ := hdiff hn hsize x (hx.trans heq)
  rw [hy,hxg] at hW
  obtain ⟨mx,bx⟩ := error_estimate (d₀.slice t ht.1) hh hh' hn hr
  have hi := (integrable_law_iff k.profile.toPositiveDensity).mpr j.reference
  have hY (v) : refFlux h u t v = smooth h (u t) v •
      (meanFlux (smooth h (u t)) v + fluxError h (u t) v) := by
    rw [smul_add,(d₀.slice t ht.1).flux_error_eq hh hh']
    exact (add_sub_cancel _ _).symm
  have res := Balance.rate k j.obs hg hf j.velocity hi j.particle hK hW
    sep.positive sep.small hc hm hu (sep.elliptic _ k.profile) sep.absorb mx
    (comparisonScale_pos _ _ _ _) bx hY
  dsimp only at res
  rw [Real.sq_sqrt (firstAction_nonneg hg' y.profile.pos)] at res
  exact res

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open First Cross DualFlux Balance
open scoped ContDiff

variable {L J K T : ℝ}

/-- Proposition 13.2 for the weak initial class. The integral runs up to
T even when the marginal entropy is evaluated at an earlier time.
The two integrability clauses rule out the default value of the integral
for nonintegrable functions. -/
theorem smoothed_action_of_sobolev
    (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ p ∈ Ioo (1:ℝ) 2, ∃ M > (0:ℝ), ∃ C > (0:ℝ), ∃ n₀ : ℕ,
    ∀ u, SobolevData L J K (u 0) → SobolevFlow (u 0) u →
    AllPowers u T p M ∧
    ∀ {n : ℕ} (hn : 1 ≤ n), n₀ ≤ n →
      let h := smoothingRadius n ((p-1)/200)
      let f := fun t => smooth h (u t)
      ∀ {P : ℝ → Configuration n → ℝ}, IsWeakKacSolution P →
        P 0 =ᵐ[volume] tensorDensity (f 0) →
        ∃ g, FirstRegular hn P g ∧
          (∀ t ∈ Icc 0 T, 0 ≤ firstAction (g t) (f t)) ∧
          (∀ t ∈ Icc 0 T, Integrable (fun v => cost (phi (g t) (f t)) v * (g t v + f t v))) ∧
          IntervalIntegrable (fun t => firstAction (g t) (f t)) volume 0 T ∧
          ∀ t ∈ Icc 0 T, firstEntropy hn (P t) (f t) +
            (∫ s in (0:ℝ)..T, firstAction (g s) (f s)) ≤ C / (n:ℝ)^2 := by
  obtain ⟨l,hl,U,hU,G,_,H,_,hd⟩ := power_data_of_control (SobolevData.bounds hL hJ hK)
  obtain ⟨p,hp,M,hM,hchain⟩ := exact_first_chain_of_sobolev hL hJ hK hT
  let η := (p-1)/200
  have hη : 0 < η := div_pos (sub_pos.mpr hp.1) (by norm_num)
  obtain ⟨τ,hτ,r,hr,hr',hrτ,he,he'⟩ := choose_explicit_moment hp.1 hp.2.le
  obtain ⟨hl',hU',hc,hQ⟩ := common_constants hl hU hp.1 hM
  obtain ⟨D,hD,n₀,hΔ⟩ := Trace.differences hl' hU' G H hc hQ hr hτ hrτ hη he he'
  obtain ⟨a,ha,b,d,hsep⟩ := separation hl hU G p M
  let B := trajectoryCost l U G H p M D d r
  have hB : 0 ≤ B := rateCost_nonneg _ _ _ _ _ _ _ _ _ _ _
  let c := a/4
  have hcp : 0 < c := by unfold c; positivity
  let R := growth (c/2) B
  have hR : 0 ≤ R := growth_nonneg (half_pos hcp) hB
  let S := R * (T + M) * exp (R * T)
  have hS : 0 ≤ S := by unfold S; positivity
  refine ⟨p,hp,M,hM,1+(4+(c/2)⁻¹)*S,by positivity,max n₀ (3*(8*(8*r+4))),?_⟩
  intro u hi hu
  obtain ⟨hall,hstart⟩ := hchain u hi hu
  refine ⟨hall,?_⟩
  intro n hn hsize h f P hw h₀
  have hh : 0 < h := smoothingRadius_pos hn η
  have hh' : h ≤ 1 := smoothingRadius_le_one hn hη.le
  have hb : (n:ℝ) * h^2 ≤ 1 := smoothingRadius_budget hn hη.le
  obtain ⟨hs,hq⟩ := max_le_iff.mp hsize
  have hq' : 8*(8*(r:ℝ)+4) ≤ ↑(n/3) := by
    exact_mod_cast (show 8*(8*r+4) ≤ n/3 by omega)
  obtain ⟨A,g,e,hpower,hint,heq⟩ := hstart hn hh hh' hb hw h₀
  have hv := hu.complete
  have hf : Continuous (u 0) :=
    hv.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  have ht (v) : ContinuousOn (fun t => u t v) (Ici 0) :=
    hv.joint.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hz =>
      ⟨hz,mem_univ _⟩
  have ha₀ := hi.control hf hL hJ hK
  have d₀ := hd u ha₀ hv.trajectory hv.smooth hv.norms
  obtain ⟨σ,hσ⟩ := hv.trajectory.exists_frame
  have hgrad := hσ.gradient_continuous_of_local_norms ha₀ hv.smooth hv.norms
  have z := d₀.averaged ht hgrad hh hh' 0 le_rfl
  obtain ⟨hcost,hstep⟩ := flux_with_action e d₀ ht z hp.1 hp.2.le hM hall hh hh' hb hpower
    hr hr' hq' hs rfl hsep hD hΔ
  let Z (t) := firstAction (g t) (f t)
  let E (t) := entropy (g t) (f t)
  let Y (t) := loss (P t) (f t) (shiftScore (f t) (A t)) p
  have hz (t) (h : t ∈ Icc 0 T) : 0 ≤ Z t :=
    firstAction_nonneg (e.data t h.1).2.1 (e.positive t h.1).pos
  have hcomp (t) (h : t ∈ Icc 0 T) := first_entropy_comparison hn
    (e.transfer t h.1).pair (e.positive t h.1) (e.regular.repr t h.1)
  have hE (t) (h : t ∈ Icc 0 T) : 0 ≤ E t := (hcomp t h).2.1
  have hzero := initial_entropy hn (e.positive 0 le_rfl) h₀ (e.regular.repr 0 le_rfl)
  simp only [hzero,sub_zero] at heq
  have hy : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] Y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact loss_nonneg (e.transfer t h.1.le).pair _ _
  obtain ⟨iz,hrate⟩ := comparison_with_action hn hT hcp hB hM.le hint hpower.time
    hy hpower.loss hE (fun t h => (heq t h).le) hz (measurable_action e) hstep
  refine ⟨g,e.regular,hz,hcost,iz,fun t htime => ?_⟩
  have hnt : 0 ≤ ∫ s in (0:ℝ)..t, Z s :=
    intervalIntegral.integral_nonneg htime.1 fun s h => hz s ⟨h.1,h.2.trans htime.2⟩
  have h₁ : E t ≤ S / (n:ℝ)^2 :=
    (le_add_of_nonneg_right (mul_nonneg (half_pos hcp).le hnt)).trans (hrate t htime)
  have h₂ : c/2 * (∫ s in (0:ℝ)..T, Z s) ≤ S / (n:ℝ)^2 :=
    (le_add_of_nonneg_left (hE T ⟨hT,le_rfl⟩)).trans (hrate T ⟨hT,le_rfl⟩)
  have h₃ := (hcomp t htime).2.2.2.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have h₄ := (le_inv_mul_iff₀ (half_pos hcp)).mpr h₂
  exact (add_le_add h₃ h₄).trans
    ((show 4 * (S/(n:ℝ)^2) + (c/2)⁻¹ * (S/(n:ℝ)^2) =
      (4+(c/2)⁻¹)*S / (n:ℝ)^2 by ring).trans_le
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)))

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open Filter
open scoped ContDiff

/-! ## Removing the smoothing at the initial trace (Section 14) -/

variable {L J K T : ℝ}

/-- Sharp bounds for the original flow. No shift to a positive
initial time enters this reduction. -/
theorem direct_rates_of_sobolev
    (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), ∀ u, SobolevData L J K (u 0) → SobolevFlow (u 0) u →
      ∀ {n : ℕ}, 0 < n → ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
        F 0 =ᵐ[volume] tensorDensity (u 0) → LocalRates B T F u := by
  obtain ⟨p,hp,M,hM,D,hD,n₀,hact⟩ := smoothed_action_of_sobolev hL hJ hK hT
  obtain ⟨_,_,B,hB,C,hC,htr⟩ := transfer_of_sobolev hL hJ hK hT
  obtain ⟨l,hl,U,hU,_,_,_,_,hd⟩ := power_data_of_control (SobolevData.bounds hL hJ hK)
  obtain ⟨R,hR,hpair⟩ := pair_bound hp.1
  let η := (p-1)/200
  have hη : 0 < η := div_pos (sub_pos.mpr hp.1) (by norm_num)
  let A := firstConstant B C D η
  let W := (n₀:ℝ)^2 * (M / (p-1))
  let E := max A W
  have hA : 0 < A := by unfold A firstConstant; positivity
  have hE : 0 < E := hA.trans_le (le_max_left _ _)
  have hp' := sub_pos.mpr hp.1
  refine ⟨E + localConstant p R M,by unfold localConstant; positivity,?_⟩
  intro u hi hu n hn F hF h₀
  obtain ⟨hall,hsharp⟩ := hact u hi hu
  obtain ⟨_,_,_,hx⟩ := (hall hn F hF).1 h₀
  have hv := hu.complete
  have hc : Continuous (u 0) :=
    hv.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  have d := hd u (hi.control hc hL hJ hK) hv.trajectory hv.smooth hv.norms
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) : LocalRate (E + localConstant p R M) (F t) (u t) := by
    have hw := transfer_law hl hU hn (d.profile 0 le_rfl) hc
      (d.profile t ht.1) (d.diff t ht.1).continuous hF h₀ ht.1
    have hf := (d.profile t ht.1).toPositiveDensity
    refine local_rate hn hp.1 hR.le hM.le hE.le hf hw (hx.moments t ht).1
      (hx.moments t ht).2 (hpair _ hf) ?_
    rcases lt_or_ge n n₀ with hsmall | hlarge
    · exact (first_small hn hsmall hp.1 hM.le hf hw (hx.moments t ht).1
        (hx.moments t ht).2).trans (div_le_div_of_nonneg_right (le_max_right A W) (sq_nonneg _))
    have hh := smoothingRadius_pos hn η
    have hh' := smoothingRadius_le_one hn hη.le
    have hb := smoothingRadius_budget hn hη.le
    obtain ⟨P,hP,hinit,_⟩ := d.smooth_solution hh hh' hn
    have he := EventuallyEq.of_eq (f := P 0) (l := ae volume) hinit
    obtain ⟨g,_,hpos,_,_,hcomb⟩ := hsharp hn hlarge hP he
    have hfg := intervalIntegral.integral_nonneg (μ := volume) hT hpos
    have hv' := htr u hi hu hn hh hh' hb hF hP h₀ he t ht
    exact (hv'.remove hη hB.le hC.le ((le_add_of_nonneg_right hfg).trans (hcomb t ht))).trans
      (div_le_div_of_nonneg_right (le_max_left A W) (sq_nonneg _))
  refine ⟨hpoint,?_,?_⟩
  · intro k hk hkn
    refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (hpoint t ht).entropy hk hkn
  · intro k hk hkn
    refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact (hpoint t ht).distance hk hkn

/-- The direct argument starts with a law defined up to null sets and
provides the same conclusion as Sharp.local_from_law. -/
theorem direct_rates_from_law (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ B > (0:ℝ), ∀ {f : Velocity → ℝ}, SobolevLaw L J K f →
      ∃ u, u 0 =ᵐ[volume] f ∧ SobolevFlow (u 0) u ∧
        (∀ b, IsLandauSolution b →
          ContDiffOn ℝ ∞ (Function.uncurry b) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau b →
          b 0 =ᵐ[volume] f → EqOn u b (Ici 0)) ∧
        ∀ {n : ℕ}, 0 < n →
        (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
          F 0 =ᵐ[volume] tensorDensity f ∧ UniqueWeakKacFrom F) ∧
        ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
          F 0 =ᵐ[volume] tensorDensity f → LocalRates B T F u := by
  obtain ⟨B,hB,h⟩ := direct_rates_of_sobolev hL hJ hK hT
  refine ⟨B,hB,?_⟩
  intro f hi
  obtain ⟨g,hg,he,hg'⟩ := hi.representative hJ.le
  obtain ⟨u,hu⟩ := hg'.flow hg hL hJ hK
  have h₀ := hu.reference.initial
  have hu' : SobolevFlow (u 0) u := by rwa [h₀]
  have hi' : SobolevData L J K (u 0) := by rwa [h₀]
  refine ⟨u,(EventuallyEq.of_eq h₀).trans he,hu',
    fun b hb hs hn he' => hu.unique b hb hs hn (he.trans he'.symm),?_⟩
  intro n hn
  obtain ⟨F,hF,hinit,huniq⟩ := hg'.exists_unique_kac hL hg hn
  have hp := tensorDensity_congr_ae (n := n) he
  have hx := h u hi' hu' hn
  rw [h₀] at hx
  exact ⟨⟨F,hF,(EventuallyEq.of_eq hinit).trans hp,huniq⟩,
    fun G hG hstart => hx G hG (hstart.trans hp.symm)⟩

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript

/-! ## Empirical fluctuations for bounded Borel tests (Corollary 1.4)

EmpiricalExchange and EmpiricalVariance work with continuous tests.
Here we use the measurable marginal identity in the same argument. -/

namespace BorelTests
open Finset
open Empirical (abs_mean_le bounded_product average_diff_le)

variable {N k : ℕ} {D : Configuration N → ℝ} {φ : Velocity → ℝ} {a ε : ℝ}

theorem measurable_tensor {ψ : Fin k → Velocity → ℝ} (hc : ∀ i, Measurable (ψ i)) :
    Measurable (tensorTest ψ) :=
  Finset.measurable_prod _ fun i _ => (hc i).comp (measurable_pi_apply i)

theorem measurable_average (hc : Measurable φ) :
    Measurable (fun V : Configuration N => empiricalAverage φ V) :=
  (Finset.measurable_sum _ fun i _ => hc.comp (measurable_pi_apply i)).div_const _

theorem integrable_test (hi : Integrable D) {u : Configuration N → ℝ}
    (hc : Measurable u) (hb : ∀ V, |u V| ≤ 1) :
    Integrable (fun V => u V * D V) :=
  hi.bdd_mul hc.aestronglyMeasurable ⟨1,fun V => by rw [Real.norm_eq_abs]; exact hb V⟩

theorem integral_average_mul (hi : Integrable D) (hc : Measurable φ) (hb : ∀ v, |φ v| ≤ 1)
    {W : Configuration N → ℝ} (hw : Measurable W) (hu : ∀ V, |W V| ≤ 1) :
    (∫ V, empiricalAverage φ V * W V * D V) =
      (∑ j, ∫ V, φ (V j) * W V * D V) / N := by
  have hterm (j : Fin N) : Integrable (fun V => φ (V j) * W V * D V) :=
    integrable_test hi ((hc.comp (measurable_pi_apply j)).mul hw)
      (bounded_product (fun V => hb (V j)) hu)
  simp only [empiricalAverage,div_mul_eq_mul_div,sum_mul,integral_div]
  rw [integral_finset_sum _ (fun i _ => hterm i)]

private theorem average_diff (hN : 0 < N) (a : Fin N → ℝ) (b : ℝ) :
    |(∑ i, a i) / N - b| ≤ (∑ i, |a i - b|) / N := by
  have he : (∑ i, a i) / N - b = (∑ i, (a i - b)) / N := by
    have hn : (N:ℝ) ≠ 0 := by positivity
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [he,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem average_off_range (hN : 0 < N) {a : Fin N → ℝ} {b : ℝ}
    (ι : Fin k ↪ Fin N) (ha : ∀ i, |a i| ≤ 1) (hb : |b| ≤ 1)
    (he : ∀ i, i ∉ Set.range ι → a i = b) :
    |(∑ i, a i) / N - b| ≤ 2 * k / N := by
  refine (average_diff hN a b).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  let s := univ.map ι
  have hsum : ∑ i, |a i - b| = ∑ i ∈ s, |a i - b| := by
    refine (sum_subset (subset_univ s) ?_).symm
    intro i _ hi
    have hr : i ∉ Set.range ι := by
      rintro ⟨j,rfl⟩
      exact hi (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
    rw [he i hr,sub_self,abs_zero]
  rw [hsum]
  have hu (i : Fin N) : |a i - b| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (ha i) hb).trans_eq (by norm_num))
  refine (sum_le_sum (s := s) fun i _ => hu i).trans_eq ?_
  simp [s,mul_comm]

theorem coordinate_test (hx : ExchangeableDensity D) (hi : Integrable D)
    (hk : k ≤ N) (ι : Fin k ↪ Fin N) {ψ : Fin k → Velocity → ℝ}
    (hc : ∀ i, Measurable (ψ i)) (hb : ∀ i v, |ψ i v| ≤ 1) :
    (∫ V, tensorTest ψ (V ∘ ι) * D V) =
      ∫ W, tensorTest ψ W * marginalDensity hk D W :=
  hx.marginal_of_integrable hi hk ι _ (measurable_tensor hc)
    fun W => by rw [Real.norm_eq_abs]; exact abs_tensorTest_le hb W

/-- Every one-coordinate mean agrees with the first marginal. -/
theorem coordinate_one (hx : ExchangeableDensity D) (hi : Integrable D)
    (hN : 1 ≤ N) (hc : Measurable φ) (hb : ∀ v, |φ v| ≤ 1) (j : Fin N) :
    (∫ V, φ (V j) * D V) =
      ∫ W, tensorTest (fun _ : Fin 1 => φ) W * marginalDensity hN D W := by
  let ι : Fin 1 ↪ Fin N := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
  have h := coordinate_test hx hi hN ι (ψ := fun _ => φ) (fun _ => hc) (fun _ => hb)
  have he (V : Configuration N) : tensorTest (fun _ : Fin 1 => φ) (V ∘ ι) = φ (V j) := by
    simp [tensorTest,ι]
  simp only [he] at h
  exact h

theorem mean_eq (hx : ExchangeableDensity D) (hi : Integrable D)
    (hN : 1 ≤ N) (hc : Measurable φ) (hb : ∀ v, |φ v| ≤ 1) :
    (∫ V, empiricalAverage φ V * D V) =
      ∫ W, tensorTest (fun _ : Fin 1 => φ) W * marginalDensity hN D W := by
  have h := integral_average_mul hi hc hb (W := fun _ => 1) measurable_const (by simp)
  simp only [mul_one, coordinate_one hx hi hN hc hb,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [h]
  have hn : (N:ℝ) ≠ 0 := by positivity
  field_simp

theorem measurable_coordinates {ψ : Fin k → Velocity → ℝ}
    (hc : ∀ i, Measurable (ψ i)) (ι : Fin k ↪ Fin N) :
    Measurable (fun V : Configuration N => tensorTest ψ (V ∘ ι)) :=
  (measurable_tensor hc).comp (measurable_pi_lambda _ fun i => measurable_pi_apply (ι i))

/-- The cost of replacing one distinct coordinate by the empirical mean
is at most twice the fraction of labels already in use. -/
theorem fresh_label (hx : ExchangeableDensity D) (hn : 0 ≤ᵐ[volume] D) (hm : (∫ V, D V) = 1)
    (hk : k+1 ≤ N) (ι : Fin k ↪ Fin N) {ψ : Fin (k+1) → Velocity → ℝ}
    (hc : ∀ i, Measurable (ψ i)) (hb : ∀ i v, |ψ i v| ≤ 1) :
    |(∫ V, empiricalAverage (ψ 0) V * tensorTest (fun i : Fin k => ψ i.succ) (V ∘ ι) * D V) -
      (∫ W, tensorTest ψ W * marginalDensity hk D W)| ≤ 2 * k / N := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  let W (V : Configuration N) := tensorTest (fun i : Fin k => ψ i.succ) (V ∘ ι)
  have hw : Measurable W := measurable_coordinates (fun i => hc i.succ) ι
  have hu : ∀ V, |W V| ≤ 1 := fun V => abs_tensorTest_le (fun i => hb i.succ) _
  rw [integral_average_mul hi (hc 0) (hb 0) hw hu]
  refine average_off_range (by omega) ι (fun i =>
    abs_mean_le hn hm (bounded_product (fun V => hb 0 (V i)) hu)) ?_ ?_
  · rw [← coordinate_test hx hi hk (Fin.castLEEmb hk) hc hb]
    exact abs_mean_le hn hm fun V => abs_tensorTest_le hb _
  intro j hj
  let η : Fin (k+1) ↪ Fin N := ⟨Fin.cons j ι,
    Fin.cons_injective_iff.mpr ⟨hj,ι.injective⟩⟩
  rw [← coordinate_test hx hi hk η hc hb]
  apply integral_congr_ae
  filter_upwards with V
  simp only [W,tensorTest,Function.comp_apply,Fin.prod_univ_succ,η,
    Function.Embedding.coeFn_mk,Fin.cons_zero,Fin.cons_succ]

theorem moment_two (hx : ExchangeableDensity D) (hn : 0 ≤ᵐ[volume] D) (hm : (∫ V, D V) = 1)
    (hN : 2 ≤ N) (hc : Measurable φ) (hb : ∀ v, |φ v| ≤ 1) :
    |(∫ V, (empiricalAverage φ V)^2 * D V) -
      (∫ W, tensorTest (fun _ : Fin 2 => φ) W * marginalDensity hN D W)| ≤ 2 / N := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  simp_rw [sq]
  rw [integral_average_mul hi hc hb (measurable_average hc) (abs_empiricalAverage_le hb)]
  apply average_diff_le (by omega)
  intro i
  let ι : Fin 1 ↪ Fin N := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have h := fresh_label hx hn hm hN ι (ψ := fun _ => φ) (fun _ => hc) (fun _ => hb)
  have he (V : Configuration N) : tensorTest (fun _ : Fin 1 => φ) (V ∘ ι) = φ (V i) := by
    simp [tensorTest,ι]
  simp only [he,Nat.cast_one,mul_one] at h
  simp_rw [show ∀ V : Configuration N, φ (V i) * empiricalAverage φ V = empiricalAverage φ V * φ (V i) from fun V => mul_comm _ _]
  exact h

private theorem integrable_two (hi : Integrable D) (hc : Measurable φ) (hb : ∀ v, |φ v| ≤ 1) :
    Integrable (fun V => (empiricalAverage φ V)^2 * D V) := by
  simp_rw [sq]
  exact integrable_test hi ((measurable_average hc).mul (measurable_average hc))
    (bounded_product (abs_empiricalAverage_le hb) (abs_empiricalAverage_le hb))

theorem integrable_variance (hi : Integrable D) (hc : Measurable φ) (hb : ∀ v, |φ v| ≤ 1)
    (a : ℝ) : Integrable (fun V => (empiricalAverage φ V - a)^2 * D V) := by
  have h₁ := integrable_test hi (measurable_average hc) (abs_empiricalAverage_le hb)
  have h₂ := integrable_two hi hc hb
  refine ((h₂.sub (h₁.const_mul (2*a))).add (hi.const_mul (a^2))).congr ?_
  filter_upwards with V
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

/-- Uniform bound at a fixed count and arbitrary target in the unit interval. -/
theorem variance_le (hx : ExchangeableDensity D) (hn : 0 ≤ᵐ[volume] D) (hm : (∫ V, D V) = 1)
    (hN : 2 ≤ N) (hc : Measurable φ) (hb : ∀ v, |φ v| ≤ 1) (ha : |a| ≤ 1) :
    (∫ V, (empiricalAverage φ V - a)^2 * D V) ≤ 2 / N +
      |(∫ W, tensorTest (fun _ : Fin 2 => φ) W * marginalDensity hN D W) - a^2| +
      2 * |(∫ W, tensorTest (fun _ : Fin 1 => φ) W * marginalDensity (by omega : 1 ≤ N) D W) - a| := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have h₁ := integrable_test hi (measurable_average hc) (abs_empiricalAverage_le hb)
  have h₂ := integrable_two hi hc hb
  have he (V : Configuration N) : (empiricalAverage φ V - a)^2 * D V =
      (empiricalAverage φ V)^2 * D V - 2*a * (empiricalAverage φ V * D V) + a^2 * D V := by
    ring
  simp_rw [he]
  rw [integral_add (h₂.sub' (h₁.const_mul (2*a))) (hi.const_mul (a^2)),
    integral_sub h₂ (h₁.const_mul (2*a)),integral_const_mul,integral_const_mul,hm,
    ← mean_eq hx hi (by omega : 1 ≤ N) hc hb]
  have hu : -a * ((∫ V, empiricalAverage φ V * D V) - a) ≤
      |(∫ V, empiricalAverage φ V * D V) - a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  linarith only [(abs_le.mp (moment_two hx hn hm hN hc hb)).2,hu,
    le_abs_self ((∫ W, tensorTest (fun _ : Fin 2 => φ) W * marginalDensity hN D W) - a^2)]

/-- Chebyshev's inequality in the density convention of the paper. -/
theorem probability_le (hn : 0 ≤ᵐ[volume] D) (hi : Integrable D)
    (hc : Measurable φ) (hb : ∀ v, |φ v| ≤ 1) (a : ℝ) (hε : 0 < ε) :
    (∫ V in {V : Configuration N | ε ≤ |empiricalAverage φ V - a|}, D V) ≤
      (∫ V, (empiricalAverage φ V - a)^2 * D V) / ε^2 := by
  let s := {V : Configuration N | ε ≤ |empiricalAverage φ V - a|}
  have hs : MeasurableSet s := measurableSet_le measurable_const
    ((measurable_average hc).sub measurable_const).abs
  rw [le_div_iff₀ (by positivity),mul_comm,← integral_const_mul]
  refine le_trans (b := ∫ V in s, (empiricalAverage φ V - a)^2 * D V) ?_
    (setIntegral_le_integral (integrable_variance hi hc hb a) ?_)
  · refine integral_mono_ae (hi.const_mul _).integrableOn
      (integrable_variance hi hc hb a).integrableOn ?_
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hn] with V hv hd
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hε.le (show ε ≤ |empiricalAverage φ V - a| from hv) 2).trans_eq
        (sq_abs _)) hd
  · filter_upwards [hn] with V hv
    exact mul_nonneg (sq_nonneg _) hv

end BorelTests

/-- Finite-count empirical estimate for a real Borel test. The left
side uses the density of the event, with the same normalization as
the L¹ distances on the right. -/
theorem empirical_bound {n : ℕ} {F : Configuration n → ℝ} {f φ : Velocity → ℝ} {ε : ℝ}
    (hn : 2 ≤ n) (hx : ExchangeableDensity F) (h : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hc : Measurable φ) (hb : ∀ v, |φ v| ≤ 1) (hε : 0 < ε) :
    ε^2 * (∫ V in {V : Configuration n | ε ≤ |empiricalAverage φ V - ∫ v, φ v * f v|}, F V) ≤
      2/n + 2 * (∫ W, |marginalDensity (by omega : 1 ≤ n) F W - tensorDensity f W|) +
        (∫ W, |marginalDensity hn F W - tensorDensity f W|) := by
  let a := ∫ v, φ v * f v
  have htest (k : ℕ) (hkn : k ≤ n) :
      |(∫ W, tensorTest (fun _ : Fin k => φ) W * marginalDensity hkn F W) - a ^ k| ≤
        ∫ W, |marginalDensity hkn F W - tensorDensity f W| := by
    have hm := h.marginal hf hkn
    have hu := bounded_observation hm.integrable_left hm.integrable_right
      (BorelTests.measurable_tensor (ψ := fun _ : Fin k => φ) (fun _ => hc))
      (B := 1) (fun V => by rw [Real.norm_eq_abs]; exact abs_tensorTest_le (fun _ => hb) V)
    rw [integral_tensorTest,Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul] at hu
    exact hu
  have h₁ := htest 1 (by omega)
  rw [pow_one] at h₁
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < ε^2)]
  refine (BorelTests.probability_le h.nonneg h.integrable_left hc hb a hε).trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (BorelTests.variance_le hx h.nonneg h.mass hn hc hb (Empirical.abs_target_le hf hb)).trans ?_
  rw [add_right_comm]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ zero_le_two)) (htest 2 hn)

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open Filter
open scoped ContDiff

/-! ## Quantifiers and normalizations of the main statements -/

variable {L J K : ℝ}

/-- Theorem 1.1. Choose the constants before the law and use one
trajectory for all horizons. The proof uses the direct reduction. -/
theorem direct_rates_all_horizons (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) :
    ∃ C : ℝ → ℝ, (∀ T, 0 ≤ T → 0 < C T) ∧
    ∀ {f : Velocity → ℝ}, SobolevLaw L J K f →
      ∃ u, u 0 =ᵐ[volume] f ∧ SobolevFlow (u 0) u ∧
      ∀ {n : ℕ}, 0 < n →
        (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
          F 0 =ᵐ[volume] tensorDensity f ∧ UniqueWeakKacFrom F) ∧
        ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
          F 0 =ᵐ[volume] tensorDensity f →
          ∀ T, 0 ≤ T → FiniteRate (C T) T u F ∧ LocalRates (C T) T F u := by
  choose B hB hr using fun T : ℝ =>
    direct_rates_of_sobolev hL hJ hK (le_max_left 0 T)
  refine ⟨B,fun T _ => hB T,?_⟩
  intro f hi
  obtain ⟨g,hg,he,hg'⟩ := hi.representative hJ.le
  obtain ⟨u,hu⟩ := hg'.flow hg hL hJ hK
  have h₀ := hu.reference.initial
  have he' := (EventuallyEq.of_eq h₀).trans he
  refine ⟨u,he',by rwa [h₀],?_⟩
  intro n hn
  obtain ⟨F,hF,hinit,huniq⟩ := hg'.exists_unique_kac hL hg hn
  refine ⟨⟨F,hF,(EventuallyEq.of_eq hinit).trans (tensorDensity_congr_ae he),huniq⟩,?_⟩
  intro G hG hG₀ T hT
  have h : SobolevFlow (u 0) u := by rwa [h₀]
  have hi' : SobolevData L J K (u 0) := by rwa [h₀]
  have hx := hr T u hi' h hn G hG
    (hG₀.trans (tensorDensity_congr_ae he'.symm))
  rw [max_eq_right hT] at hx
  exact ⟨hx.finite (hB T).le hT hn,hx⟩

/-- The lower inequalities of Theorem 1.1, expanded from Matching.
Both the time and the particle threshold precede every block size. -/
theorem gaussian_block_lower {A : Velocity →L[ℝ] Velocity} {f : Velocity → ℝ}
    (hg : Lower.Anisotropic A f) :
    ∃ u, Landau.Reference f u ∧ ∀ T : ℝ, 0 < T →
      ∃ t ∈ Ioc 0 T, ∃ b > (0:ℝ), ∃ n₀ : ℕ, ∀ {n : ℕ}, 0 < n → n₀ ≤ n →
      ∀ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P →
        P 0 =ᵐ[volume] tensorDensity f →
        ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
          b * ((k:ℝ)/n) ≤ (∫ V, |marginalDensity hkn (P t) V - tensorDensity (u t) V|) ∧
          b^2 / 2 * ((k:ℝ)/n)^2 ≤ totalEntropy (marginalDensity hkn (P t)) (tensorDensity (u t)) := by
  obtain ⟨u,hu,ho⟩ := optimal_from_initial hg
  refine ⟨u,hu,fun T ht => ?_⟩
  obtain ⟨_,_,b,hb,t,hT,n₀,h⟩ := ho T ht
  refine ⟨t,hT,b,hb,n₀,?_⟩
  intro n hn hlarge P hP h₀
  rw [← hu.initial] at h₀
  exact ((h hn).2 P hP h₀).2 hlarge

/-- Theorem 1.2 with the two bounds combined pointwise. We use the
two-time comparison directly, so this proof never infers a pointwise
bound from an unqualified real supremum. -/
theorem simultaneous_entropy_bounds (a : InitialBounds) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {f : Velocity → ℝ} (hi : InitialDensity a f) {n : ℕ}, 0 < n →
    ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
      F 0 =ᵐ[volume] tensorDensity f → ∀ t : ℝ, 0 ≤ t →
      let u := Landau.flow hi
      let E := min (A * exp (B*t) / n) (C * exp (-c * (log n) ^ (2 / 5 : ℝ)))
      EntropyPair (F t) (tensorDensity (u t)) ∧
      normalizedEntropy (F t) (tensorDensity (u t)) ≤ E ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
        totalEntropy (marginalDensity hkn (F t)) (tensorDensity (u t)) ≤ k * E ∧
        (∫ x, |marginalDensity hkn (F t) x - tensorDensity (u t) x|) ≤ √(2*k*E) := by
  obtain ⟨A,hA,B,hB,hr⟩ := inverse_from_initial a
  obtain ⟨_,_,_,_,_,_,_,_,C,hC,c,hc,hcmp⟩ :=
    SectionSix.comparison a.H₀ a.I₀ a.gaussian_pos a.gradient_pos
  obtain ⟨D,hD,d,hd,h⟩ := logarithmic_switch hA hB hC hc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,horig⟩ := original_from_initial a
  refine ⟨A,hA,B,hB,D,hD,d,hd,?_⟩
  intro f hi n hn F hF h₀ t ht u E
  have hu := Landau.reference hi
  have hstart : F 0 =ᵐ[volume] tensorDensity (u 0) := by
    unfold u
    rwa [hu.initial]
  have htime := ((hcmp (a := a) rfl rfl rfl rfl u (hu.density hi) hu.solution hu.smooth
    (fun t ht => hu.mass t ht.le) hu.fisher).2 hn F hF hstart).time
  have hfull : normalizedEntropy (F t) (tensorDensity (u t)) ≤ E := by
    refine le_min (((hr hi hn).2 F hF h₀ t ht).full t ⟨ht,le_rfl⟩) ?_
    exact h hn (fun t => normalizedEntropy (F t) (tensorDensity (u t)))
      (fun s hs => ((hr hi hn).2 F hF h₀ s hs).full s ⟨hs,le_rfl⟩) htime t ht
  have ho := ((horig hi).2.2.2 hn).2 F hF h₀
  refine ⟨ho.entropy_pair t ht,hfull,?_⟩
  intro k hk hkn
  have hchain := ho.chain t ht hk hkn
  constructor
  · rw [totalEntropy_eq hk]
    exact mul_le_mul_of_nonneg_left (hchain.1.trans hfull) (Nat.cast_nonneg _)
  exact (hchain.2.1.trans hchain.2.2.1).trans
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfull (by positivity)))

/-- The extended identity of Proposition 1.5 includes an infinite
second moment. The original Square.second_le supplies one direction. -/
theorem second_moment_eq {n : ℕ} {F : Configuration n → ℝ} {g : Velocity → ℝ}
    (hf : Integrable F) (h₁ : (∫ V, F V) = 1) (hg : PositiveDensity g) :
    Square.secondMoment F g = Square.chiSquare F g + 1 := by
  by_cases hc : Square.secondMoment F g = ⊤
  · exact le_antisymm (Square.second_le hf h₁ hg) (hc.symm ▸ le_top)
  let G := tensorDensity (N := n) g
  let R := fun V => (F V - G V)^2 / G V
  let Q := fun V => F V^2 / G V
  have hi : Integrable G := tensorDensity_integrable hg.integrable
  have hp (V : Configuration n) : 0 < G V := tensorDensity_pos hg.pos _
  have hm : (∫ V, G V) = 1 := tensorDensity_mass_one hg.mass
  have hR : 0 ≤ᵐ[volume] R := ae_of_all _ fun V => div_nonneg (sq_nonneg _) (hp V).le
  have hQ : 0 ≤ᵐ[volume] Q := ae_of_all _ fun V => div_nonneg (sq_nonneg _) (hp V).le
  have hmQ : AEStronglyMeasurable Q volume :=
    ((hf.aemeasurable.pow_const 2).div hi.aemeasurable).aestronglyMeasurable
  have hq : Integrable Q := (lintegral_ofReal_ne_top_iff_integrable hmQ hQ).mp hc
  have he : Q = fun V => R V + 2 * F V - G V := by
    funext V
    unfold Q R
    have hh := hp V
    field_simp
    ring
  have hr : Integrable R := by
    have he' : R = fun V => Q V + G V - 2 * F V := by
      rw [he]
      funext V
      ring
    rw [he']
    exact (hq.add hi).sub (hf.const_mul _)
  have h : (∫ V, Q V) = (∫ V, R V) + 1 := by
    rw [he,integral_sub (hr.add'' (hf.const_mul _)) hi,integral_add hr (hf.const_mul _),
      integral_const_mul,hm,h₁]
    ring
  change (∫⁻ V, ENNReal.ofReal (Q V)) = (∫⁻ V, ENNReal.ofReal (R V)) + 1
  rw [← ofReal_integral_eq_lintegral_ofReal hq hQ,← ofReal_integral_eq_lintegral_ofReal hr hR,
    h,ENNReal.ofReal_add (integral_nonneg_of_ae hR) zero_le_one,ENNReal.ofReal_one]

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open Filter
open scoped ContDiff Topology

/-! ## Keeping the time factor in the power argument (Sections 9 and 15) -/

variable {L J K : ℝ}

/-- The halfway exponent has an explicit gap at each time. -/
theorem reciprocal_gap {C p₀ t : ℝ} (hC : 0 ≤ C) (hp : 1 < p₀) (ht : 0 ≤ t) :
    (1 - 1 / p₀) * exp (-C*t) ≤ 2 * (fixedPower C p₀ t - 1) := by
  let z := (1 - 1 / p₀) * exp (-C*t)
  have hp' : 0 < p₀ := zero_lt_one.trans hp
  have hz : z < 1 := by
    have h := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) ht)
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ((div_lt_one hp').mpr hp).le) h).trans_lt
      (sub_lt_self _ (one_div_pos.mpr hp'))
  have h : 1 + z ≤ movingPower C p₀ t := by
    change 1 + z ≤ 1 / (1-z)
    rw [le_div_iff₀ (sub_pos.mpr hz)]
    nlinarith only [sq_nonneg z]
  change z ≤ 2 * (fixedPower C p₀ t - 1)
  unfold fixedPower
  linarith only [h]

/-- Apply the moving-power estimate with horizon equal to the observation
time. The total entropy then vanishes at least linearly at the origin,
uniformly in the number of particles. This proof uses only the initial
weak derivative bounds. -/
theorem entropy_with_time_factor (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∀ u, SobolevData L J K (u 0) → SobolevFlow (u 0) u →
      ∀ {n : ℕ}, 0 < n → ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
      F 0 =ᵐ[volume] tensorDensity (u 0) → ∀ t : ℝ, 0 ≤ t →
      EntropyPair (F t) (tensorDensity (u t)) ∧
      totalEntropy (F t) (tensorDensity (u t)) ≤ A * t * exp (B*t) := by
  obtain ⟨l,hl,U,hU,G,hG,H,hH,hd⟩ := power_data_of_control (SobolevData.bounds hL hJ hK)
  obtain ⟨C,hC,hcmp⟩ := original_power_comparison_positive hl hU hG.le hH.le
  let a := min l 1
  let b := envelopeCost l U
  let p₀ := powerMax a b
  let z := 1 - 1 / p₀
  let D := C * (1 + p₀ * log 2)
  have ha : 0 < a := lt_min hl one_pos
  have hb : 0 < b := zero_lt_one.trans (envelopeCost_gt_one _ hU)
  have hp : 1 < p₀ := powerMax_gt_one ha hb
  have hp' := zero_lt_one.trans hp
  have hz : 0 < z := sub_pos.mpr ((div_lt_one hp').mpr hp)
  have hD : 0 < D := by
    have := log_pos (show (1:ℝ) < 2 by norm_num)
    unfold D
    positivity
  refine ⟨2*D/z,by positivity,C,hC,?_⟩
  intro u hi hu n hn F hF h₀ t ht
  have hv := hu.complete
  have hc : Continuous (u 0) :=
    hv.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  have hj (v) : ContinuousOn (fun s => u s v) (Ici 0) :=
    hv.joint.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs => ⟨hs,mem_univ _⟩
  have d := hd u (hi.control hc hL hJ hK) hv.trajectory hv.smooth hv.norms
  obtain ⟨S,hS⟩ := d.scores hn hF h₀
  have hf := d.profiles hn hF h₀ t
  have hbal := d.balance hj hv.smooth hn ht hS
  have hm := hcmp u d hn F S h₀ hS t ht (fun R _ => hbal R)
  have htime : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  obtain ⟨hint,hbound⟩ := (hf.global_estimate ha hb hC.le ht hn hm).1 t htime
  have he := (hf.envelope _ htime).entropyPair (hf.reference _ htime) ha hb hn
  have hgap := (globalPower_mem ha hb hC.le ht).1
  refine ⟨he,(entropy_of_power he hgap hint hbound).trans ?_⟩
  change D*t / (fixedPower C p₀ t - 1) ≤ 2*D/z*t*exp (C*t)
  change 1 < fixedPower C p₀ t at hgap
  rw [div_le_iff₀ (sub_pos.mpr hgap)]
  have hr := reciprocal_gap hC.le hp ht
  have h : 0 ≤ D/z*t*exp (C*t) := by positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hr h).trans_eq (by ring))
  change D*t = D/z*t*exp (C*t)*(z*exp (-C*t))
  rw [neg_mul,exp_neg]
  field_simp

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open Filter Lower First
open scoped ContDiff Topology

/-! ## The short-time expansion from a weak initial trace (Section 15) -/

variable {L J K : ℝ} {u : ℝ → Velocity → ℝ}

/-- Uniform estimates on all particle solutions over the unit time
interval, without requiring a classical Hessian at time zero. -/
theorem control_of_sobolev (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K)
    (hi : SobolevData L J K (u 0)) (hu : SobolevFlow (u 0) u) :
    ∃ l U D p M Q, Lower.Control l U D p M Q u := by
  have hv := hu.complete
  have hc : Continuous (u 0) :=
    hv.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  have ha := hi.control hc hL hJ hK
  obtain ⟨σ,hσ⟩ := hv.trajectory.exists_frame
  have hm := (controlled_inputs ha hσ hv.smooth hv.norms).momentum_of_initial hi.momentum
  obtain ⟨l,hl,U,hU,_,_,_,_,hd⟩ := power_data_of_control (SobolevData.bounds hL hJ hK)
  have d := hd u ha hv.trajectory hv.smooth hv.norms
  obtain ⟨D,hD,hr⟩ := direct_rates_of_sobolev hL hJ hK zero_le_one
  obtain ⟨p,hp,M,hM,hpower⟩ := powers_of_sobolev hL hJ hK zero_le_one
  have hw : Lower.Window l U D p M 1 u := by
    refine ⟨hl,hU,hD,hp.1,hM,?_⟩
    intro n hn P hP h₀ t ht
    obtain ⟨_,_,_,h⟩ := ((hpower u hi hu).1 hn P hP).1 h₀
    have hg := d.profile t ht.1
    have hcont := (d.diff t ht.1).continuous
    have he := transfer_law hl hU hn (d.profile 0 le_rfl) hc hg hcont hP h₀ ht.1
    exact ⟨hg,hcont,hm t ht.1,he,(hr u hi hu hn P hP h₀).pointwise t ht,
      (h.moments t ht).1,(h.moments t ht).2⟩
  have hlog : ContDiff ℝ 1 (logDensity (u 0)) :=
    d.initial.log (fun v => (hi.pos v).ne')
  have hg : Continuous (logGradient (u 0)) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.comp
      (hlog.continuous_fderiv le_rfl)
  obtain ⟨hint,hcost⟩ := ha.toBasicData.fisher hg
  obtain ⟨B,_,hb⟩ := First.cutoff_bound
  let I := √(4 * (2*J)^2)
  refine ⟨l,U,D,p,M,Lower.hardyCost I B,hw,by unfold Lower.hardyCost; positivity,?_,?_,hv.joint⟩
  · intro s
    have h := tensor_fisher_propagation_of_gradient hl hU (d.profile 0 le_rfl) d.initial
      ha.gradient_bound s.pos s.weak s.initial s.t s.time.1
    have hn : (s.n:ℝ) ≠ 0 := s.cast_pos.ne'
    rw [Cross.tensor_cost_eq (d.profile 0 le_rfl).toPositiveDensity d.initial hint,
      mul_div_cancel_left₀ _ hn] at h
    have hf : ParticleFisherBound s.density I :=
      fun i X hx hk => (h i X hx hk).trans (mul_le_mul_of_nonneg_right
        (sqrt_le_sqrt hcost) (sqrt_nonneg _))
    exact Lower.pair_hardy (s.weak.integrable s.time.1) (s.weak.nonneg _ s.time.1)
      (s.weak.mass _ s.time.1) hf hb
  obtain ⟨A,hA,B,hB,he⟩ := entropy_with_time_factor hL hJ hK
  have he' (s : Lower.Sample u) : 0 ≤ s.entropy ∧ s.entropy ≤ A*s.t*exp (B*s.t) := by
    obtain ⟨hw',ht⟩ := he u hi hu s.pos s.P s.weak s.initial s.t s.time.1
    exact ⟨hw'.totalEntropy_nonneg,ht⟩
  have ht := Lower.time_limit u
  have h := (ht.const_mul A).mul (ht.const_mul B).rexp
  rw [mul_zero,zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun s => (he' s).1) (fun s => (he' s).2)

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open Filter Lower First
open scoped ContDiff Topology InnerProductSpace

variable {l L D p M J t B C : ℝ} {u : ℝ → Velocity → ℝ}
  {φ : Velocity → ℝ} {K : Velocity × Velocity → ℝ}

/- The arguments of SharpLowerProductRate, SharpLowerIncrement and
SharpLowerShortTime use the classical initial class only to supply
particle solutions for all sample sizes. We isolate that input, keeping
the original weak pair equation, test space and joint filter. -/
private def Population (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∃ F : ℝ → Configuration n → ℝ,
    IsWeakKacSolution F ∧ F 0 = tensorDensity (u 0)

private theorem weak_profiles (h : Lower.Control l L D p M J u) (hi : Population u)
    (t : ℝ) (ht : t ∈ Icc 0 1) : GaussianProfile l L (u t) ∧ Continuous (u t) := by
  obtain ⟨P,hP,h₀⟩ := hi 2 (by decide)
  have hd := h.window.bounds (by decide : 0 < 2) P hP (.of_eq h₀) t ht
  exact ⟨hd.profile,hd.cont⟩

private theorem weak_source_continuous (h : Lower.Control l L D p M J u) (hi : Population u)
    (hk : SingularTest C K) : ContinuousOn (referenceSource u K) (Icc 0 1) := by
  obtain ⟨W,hw⟩ := majorant h.window.lower h.window.upper
  have hj := (hk.integrable (ae_of_all _ fun V => (hw.positive V).le)
    hw.integrable hw.square).norm
  have hc (v) : ContinuousOn (fun t => u t v) (Icc 0 1) :=
    h.continuity.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
      fun t ht => ⟨ht.1,mem_univ _⟩
  refine continuousOn_of_dominated
    (F := fun t V => tensorDensity (u t) V * two K V) (fun t ht =>
      (tensorDensity_integrable (weak_profiles h hi t ht).1.integrable).aestronglyMeasurable.mul
        (two_meas hk.1).aestronglyMeasurable) ?_ hj ?_
  · intro t ht
    obtain ⟨hf,hd⟩ := weak_profiles h hi t ht
    filter_upwards [hw.bound hf hd] with V hv
    simp only [norm_mul,Real.norm_of_nonneg (tensorDensity_pos hf.pos V).le,
      Real.norm_of_nonneg (hw.positive V).le]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  · filter_upwards with V
    simp only [tensorDensity,Fin.prod_univ_two]
    exact ((hc _).mul (hc _)).mul continuousOn_const

private theorem weak_increment_bound (h : Lower.Control l L D p M J u) (hi : Population u)
    (s : Sample u) (ha : Admissible φ) (i : Fin s.n)
    (he : ∀ r, ∀ hr : r ∈ Ioc 0 s.t, |(s.earlier r hr).error (weakKernel φ)| ≤ B) :
    |(s.n:ℝ) * (labelValue s.density φ i - mean (u 0) φ) -
      ((s.n:ℝ)-1) * Lower.increment u φ s.t| ≤ B*s.t := by
  obtain ⟨_,_,hk⟩ := ha.kernel
  obtain ⟨hj,hj'⟩ := h.particle s ha i
  have ht := (weak_source_continuous h hi hk.test).mono
    (Icc_subset_Icc_right (a := 0) s.time.2)
  have hu : IntegrableOn (referenceSource u (weakKernel φ)) (Ioc 0 s.t) :=
    ht.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hj',Lower.increment,← integral_const_mul,← integral_sub hj (hu.const_mul _)]
  refine integral_bound s.time.1 (fun r hr => ?_)
  have hx := he r hr
  rw [h.error_eq (s.earlier r hr) hk.test] at hx
  exact hx

private theorem identify_increment_limit {x y : ℝ} (h : ∀ n : ℕ, 2 ≤ n →
    ∃ z : ℝ, |z-x| ≤ B/n ∧ |(n:ℝ) * z - ((n:ℝ)-1) * y| ≤ C) : x = y := by
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m,hm⟩ := exists_nat_gt ((B+C+|y|) / |x-y|)
  let n := m+2
  have hn : 2 ≤ n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hn'' : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  obtain ⟨z,hz,he⟩ := h n hn
  have h₁ : |(n:ℝ)*(z-x)| ≤ B := by
    rw [abs_mul,abs_of_pos hn',mul_comm]
    exact (le_div_iff₀ hn').mp hz
  have h₂ := (div_lt_iff₀ hp).mp (hm.trans_le hn'')
  rw [← abs_of_pos hn',← abs_mul] at h₂
  rcases lt_or_ge 0 ((n:ℝ)*(x-y)) with h'|h'
  · rw [abs_of_pos h'] at h₂
    linarith only [abs_le.mp h₁,abs_le.mp he,h₂,neg_le_abs y]
  · rw [abs_of_nonpos h'] at h₂
    linarith only [abs_le.mp h₁,abs_le.mp he,h₂,le_abs_self y]

private theorem weak_continuum (h : Lower.Control l L D p M J u) (hi : Population u)
    (ha : Admissible φ) (ht : t ∈ Icc 0 1) :
    mean (u t) φ - mean (u 0) φ = Lower.increment u φ t := by
  obtain ⟨B,_,hb⟩ := h.endpoint ha
  obtain ⟨_,_,hk⟩ := ha.kernel
  obtain ⟨C,_,hc⟩ := h.error_bound hk.test
  refine identify_increment_limit (B := B) (C := C*t) (fun n hn => ?_)
  have hn' : 0 < n := by omega
  obtain ⟨P,hP,h₀⟩ := hi n hn'
  let s : Sample u := ⟨n,hn,t,ht,P,hP,.of_eq h₀⟩
  let i : Fin s.n := ⟨0,s.pos⟩
  refine ⟨labelValue s.density φ i - mean (u 0) φ,?_,
    weak_increment_bound h hi s ha i (fun r hr => hc _)⟩
  rw [sub_sub_sub_cancel_right]
  exact hb s i

private theorem weak_first_correction (h : Lower.Control l L D p M J u) (hi : Population u)
    (s : Sample u) (ha : Admissible φ) (i : Fin s.n)
    (he : ∀ r, ∀ hr : r ∈ Ioc 0 s.t, |(s.earlier r hr).error (weakKernel φ)| ≤ B) :
    |(s.n:ℝ) * (labelValue s.density φ i - mean s.ref φ) +
      (mean s.ref φ - mean (u 0) φ)| ≤ B*s.t := by
  have ht := weak_increment_bound h hi s ha i he
  rw [← weak_continuum h hi ha s.time] at ht
  unfold Sample.ref
  convert ht using 2
  ring

private theorem weak_increment_size (h : Lower.Control l L D p M J u) (hi : Population u)
    (ha : Admissible φ) :
    ∃ B, ∀ t ∈ Icc (0:ℝ) 1, |mean (u t) φ - mean (u 0) φ| ≤ B*t := by
  obtain ⟨_,_,hk⟩ := ha.kernel
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (weak_source_continuous h hi hk.test)
  refine ⟨B,fun t ht => ?_⟩
  rw [weak_continuum h hi ha ht,Lower.increment]
  exact integral_bound ht.1 fun r hr => by
    simpa only [Real.norm_eq_abs] using hB r ⟨hr.1.le,hr.2.trans ht.2⟩

private theorem weak_smooth_rows (h : Lower.Control l L D p M J u) (hi : Population u) :
    SmoothRows u := by
  intro φ hc hk
  have ha := admissible_compact hc hk
  obtain ⟨B,hb⟩ := weak_increment_size h hi ha
  obtain ⟨_,_,hK⟩ := ha.kernel
  obtain ⟨E,_,he⟩ := h.error_bound hK.test
  have ht := (time_limit u).const_mul (E+B)
  rw [mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs
  let i : Fin s.n := ⟨0,s.pos⟩
  have hd := h.bounds s
  have hv := hd.one_value ha s.pos i (h.finite s)
    (finite_product h.window.lower h.window.upper zero_lt_one hd.profile hd.cont)
  have hg := weak_first_correction h hi s ha i (B := E) (fun _ _ => he _)
  rw [Real.dist_eq,sub_zero,Sample.rowError,hv,abs_mul,abs_of_nonneg (sub_nonneg.mpr s.cast_one)]
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (abs_nonneg _)).trans ?_) hs
  rw [← abs_of_pos s.cast_pos,← abs_mul]
  have hu : |mean s.ref φ - mean (u 0) φ| ≤ B*s.t := hb s.t s.time
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hg,abs_le.mp hu]

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open Filter Lower First
open scoped Topology

variable {L J H C : ℝ} {u : ℝ → Velocity → ℝ}
  {φ : Velocity → ℝ} {K : Velocity × Velocity → ℝ}

private theorem population_of_sobolev (hL : 0 < L)
    (hi : SobolevData L J H (u 0)) (hu : SobolevFlow (u 0) u) : Population u := by
  have hc : Continuous (u 0) :=
    hu.complete.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  intro n hn
  obtain ⟨F,hF,h₀,_⟩ := hi.exists_unique_kac hL hc hn
  exact ⟨F,hF,h₀⟩

/-- Joint limit in both normalizations. The filter ranges over all
weak solutions, with no relation between count and time. -/
theorem singular_source_of_sobolev (hL : 0 < L) (hJ : 0 < J) (hH : 0 < H)
    (hi : SobolevData L J H (u 0)) (hu : SobolevFlow (u 0) u) (hk : Lower.Kernel C K) :
    Tendsto (fun s : Lower.Sample u => s.error K) (origin u) (𝓝 0) ∧
    Tendsto (fun s : Lower.Sample u => (s.n:ℝ) * pairGap s.size s.density s.ref K)
      (origin u) (𝓝 0) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := control_of_sobolev hL hJ hH hi hu
  have hp := population_of_sobolev hL hi hu
  have hf := (weak_profiles h hp 0 ⟨le_rfl,zero_le_one⟩).1.toPositiveDensity
  have he := h.source hf (weak_smooth_rows h hp) hk
  refine ⟨he,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp he (ε/2) (by positivity)] with s hs
  have ns : (2:ℝ) ≤ s.n := by exact_mod_cast s.size
  rw [Real.dist_eq,sub_zero,Lower.Sample.error,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr s.cast_one)] at hs
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos s.cast_pos]
  have hc := mul_le_mul_of_nonneg_right (show (s.n:ℝ) ≤ 2*((s.n:ℝ)-1) by linarith)
    (abs_nonneg (pairGap s.size s.density s.ref K))
  linarith only [hc,hs]

/-- The error in the first correction is uniformly small relative to
time, for every label and every weak solution with the specified trace. -/
theorem short_time_of_sobolev (hL : 0 < L) (hJ : 0 < J) (hH : 0 < H)
    (hi : SobolevData L J H (u 0)) (hu : SobolevFlow (u 0) u) (ha : Admissible φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∃ δ > (0:ℝ), ∀ s : Lower.Sample u, m ≤ s.n → s.t ≤ δ → ∀ i : Fin s.n,
      |(s.n:ℝ) * (labelValue s.density φ i - mean s.ref φ) +
        (mean s.ref φ - mean (u 0) φ)| ≤ ε*s.t := by
  obtain ⟨_,_,_,_,_,_,h⟩ := control_of_sobolev hL hJ hH hi hu
  have hp := population_of_sobolev hL hi hu
  obtain ⟨_,_,hk⟩ := ha.kernel
  have hl := (singular_source_of_sobolev hL hJ hH hi hu hk).1
  have he : ∀ᶠ s in origin u, |s.error (weakKernel φ)| ≤ ε :=
    hl.abs.eventually (ge_mem_nhds (by simpa using hε : |(0:ℝ)| < ε))
  obtain ⟨m,δ,hδ,hb⟩ := uniform_interval he
  exact ⟨m,δ,hδ,fun s hn ht i => weak_first_correction h hp s ha i
    (fun r hr => hb (s.earlier r hr) hn (hr.2.trans ht))⟩

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript
open Finset

/-! ## The ordered angular derivatives in Appendix A -/

/-- Exact trace remainder after summation of the cell identity in
Rotation.LogComparison. The two squared terms have the same sign.
No symmetry assumption on the two arrays is needed. -/
theorem angular_trace_eq (A B : Fin 3 → Fin 3 → ℝ) :
    let a := ∑ i, A i i
    let b := ∑ i, B i i
    (∑ i, ∑ j, -4 * B i i * (2 * B j j - A j j)) =
      a^2 - (2*b - a)^2 - 4*b^2 ∧
    a^2 - (2*b - a)^2 - 4*b^2 ≤ 3 * ∑ i, ∑ j, (A i j)^2 := by
  dsimp only
  constructor
  · simp only [sum_sub_distrib,← mul_sum,← sum_mul]
    ring
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => A i i) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at h
  have h' : (∑ i, A i i ^ 2) ≤ ∑ i, ∑ j, A i j ^ 2 :=
    sum_le_sum fun i _ => single_le_sum (f := fun j => (A i j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
  linarith only [h,h',sq_nonneg (2*(∑ i, B i i) - ∑ i, A i i),sq_nonneg (∑ i, B i i)]

end FengWangKac.Sharp.Manuscript

namespace FengWangKac.Sharp.Manuscript.Fixed
open Balance DualFlux Rosenthal Ghost Finset
open scoped ContDiff InnerProductSpace

/-!
## Centering the exact entropy increment at every count (Section 12)

The original Balance.identity is used with a DualFlux.Frame. This
includes a sample size condition for inverse moments. The identity
itself only needs two particles. Here we specialize the marginal,
response and column arguments of SharpBalanceCompact through
SharpBalanceIdentity to the data below. We prove integrability of
the centered terms by subtraction from the uncentered weak pairing.
Thus no moment estimate for an inverse random matrix is needed.
-/

variable {N : ℕ} {l L G H B D c Q C : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}

private structure State (l L G H : ℝ) (f : Velocity → ℝ)
    (P R : Configuration N → ℝ) (A : Configuration N → Configuration N) : Prop where
  two : 2 ≤ N
  lower : 0 < l
  upper : 0 < L
  profile : GaussianProfile l L f
  diff : Differentiable ℝ f
  flux : FluxBounds f G H
  pair : EntropyPair P (tensorDensity f)
  symm : ExchangeableDensity P
  ratio : DualFlux.Likelihood profile.toPositiveDensity P R
  weak : HasWeakScore P A
  meas : AEMeasurable (shiftScore f A) volume
  fisher : ∀ i, Integrable (fun V => ‖shiftScore f A V i‖^2 * P V)

private lemma State.positive (h : State l L G H f P R A) : 0 < N := by
  have := h.two
  omega

private lemma State.int (h : State l L G H f P R A) : Integrable P :=
  h.pair.integrable_left

private lemma fixed_budget (t : Observable P f g φ D) (h : State l L G H f P R A) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Integrable (cost φ) μ ∧ Budget (law μ N) R (fun i V => cost φ (V i)) D :=
  h.ratio.budget h.positive h.int h.pair.nonneg h.symm t.marginal t.int
    (cost_measurable t.cont) (fun _ => metricSq_nonneg _ _) t.pos t.cost_int t.bound

private lemma fixed_compact_identity (h : State l L G H f P R A) (t : Observable P f g φ D)
    (hs : ContDiff ℝ 1 g) (i : Fin N) (Y : Velocity → Velocity)
    (hc : ContDiff ℝ 1 Y) (hk : HasCompactSupport Y) :
    Integrable (fun V => ⟪Y (V i),P V • A V i⟫_ℝ) ∧
    (∫ V, ⟪Y (V i),P V • A V i⟫_ℝ) = ∫ v, ⟪Y v,gradient g v⟫_ℝ := by
  have it := compact_pair i (h.weak.integrable i) hc.continuous hk
  obtain ⟨idv,hdv⟩ := First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal
    (Cross.div_cont hc).measurable (Cross.div_int t.int hc hk) i
  let Z (V : Configuration N) := Y (V i)
  have hz : ContDiff ℝ 1 Z := hc.comp (contDiff_apply ℝ Velocity i)
  have he (V : Configuration N) :
      (particleDivergence Z i V + ⟪A V i,Z V⟫_ℝ) * P V =
      velocityDivergence Y (V i) * P V + ⟪Y (V i),P V • A V i⟫_ℝ := by
    have hd : particleDivergence Z i V = velocityDivergence Y (V i) := by
      simp only [particleDivergence,particleGradient,Z,Function.update_self,velocityDivergence]
    rw [hd,add_mul,real_inner_smul_right,real_inner_comm (Y (V i)),mul_comm (P V)]
  have hw := Skew.ibp (Skew.weak_compact h.weak h.int i) hz
    ((idv.add'' it).congr (ae_of_all _ fun V => (he V).symm)) (compact_radial i h.int hc.continuous hk)
  simp_rw [he] at hw
  rw [integral_add idv it,hdv,Cross.compact_ibp hs hc hk] at hw
  refine ⟨it,?_⟩
  simp_rw [real_inner_comm (Y _) (gradient g _)] at hw
  linarith only [hw]

private lemma fixed_absolute_pair (h : State l L G H f P R A) (t : Observable P f g φ D)
    (hs : ContDiff ℝ 1 g) (i : Fin N)
    (hy : Integrable (fun V => ⟪Y (V i),A V i⟫_ℝ * P V)) :
    Integrable (fun v => ⟪Y v,gradient g v⟫_ℝ) ∧
    (∫ V, ⟪Y (V i),A V i⟫_ℝ * P V) = ∫ v, ⟪Y v,gradient g v⟫_ℝ := by
  have hg : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.comp (hs.continuous_fderiv le_rfl)
  have he (V) : ⟪Y (V i),A V i⟫_ℝ * P V = ⟪Y (V i),P V • A V i⟫_ℝ := by
    rw [real_inner_smul_right,mul_comm]
  simp_rw [he] at hy ⊢
  exact extend_pairing i (h.weak.integrable i) hg.locallyIntegrable
    (fixed_compact_identity h t hs i) Y hy

private lemma fixed_label_small (h : State l L G H f P R A) (t : Observable P f g φ D)
    (hb : Integrable (fun v => bracket v^8 * g v)) {b : ℕ} (h₀ : b ≤ 8) (i : Fin N) :
    Integrable (fun V => bracket (V i)^b * P V) := by
  have hm : Continuous bracket := by unfold bracket; fun_prop
  exact (First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal
    (hm.pow b).measurable (Skew.bracket_small_power h₀ t.int t.pos hb) i).1

private lemma fixed_shifted_pair (h : State l L G H f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hs : ContDiff ℝ 1 g) (hb : Integrable (fun v => bracket v^8 * g v))
    (hm : Measurable Y) (hy : Integrable (fun v => ‖Y v‖^2 * g v)) (i : Fin N) :
    Integrable (fun V => ⟪shiftScore f A V i,Y (V i)⟫_ℝ * P V) ∧
    Integrable (fun v => ⟪First.phi g f v,Y v⟫_ℝ * (g v+f v)) ∧
    (∫ V, ⟪shiftScore f A V i,Y (V i)⟫_ℝ * P V) =
      ∫ v, ⟪First.phi g f v,Y v⟫_ℝ * (g v+f v) := by
  have hd := fixed_label_small h t hb (by decide : 2 ≤ 8) i
  obtain ⟨ma,ia⟩ := Skew.absolute_score_sq h.flux i h.int h.pair.nonneg h.meas (h.fisher i) hd
  have iy := (First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal
    (hm.norm.pow_const _) hy i).1
  have my := hm.comp (show Measurable (fun V : Configuration N => V i) from measurable_pi_apply _)
  have ht := square_pair h.int h.pair.nonneg my.aemeasurable ma iy ia
  simp only [Function.comp_def] at ht
  obtain ⟨it,et⟩ := fixed_absolute_pair h t hs i ht
  have iu := score_weight h.flux t.int t.pos
    (Skew.bracket_small_power (by decide : 2 ≤ 8) t.int t.pos hb)
  have mt : Measurable (fun v => ⟪Y v,logGradient f v⟫_ℝ) := by
    have hc : Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) :=
      continuous_fst.inner continuous_snd
    exact hc.measurable.comp (hm.prodMk h.flux.diff.continuous.measurable)
  have iv := square_pair t.int (ae_of_all volume t.pos) hm.aemeasurable
    h.flux.diff.continuous.aemeasurable hy iu
  obtain ⟨iw,ew⟩ := First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal mt iv i
  have e₁ (V) : ⟪shiftScore f A V i,Y (V i)⟫_ℝ * P V =
      ⟪Y (V i),A V i⟫_ℝ * P V - ⟪Y (V i),logGradient f (V i)⟫_ℝ * P V := by
    rw [real_inner_comm (Y (V i)) (shiftScore f A V i),shiftScore,Pi.sub_apply,productScore,
      inner_sub_right,sub_mul]
  have e₂ (v) : ⟪First.phi g f v,Y v⟫_ℝ * (g v+f v) =
      ⟪Y v,gradient g v⟫_ℝ - ⟪Y v,logGradient f v⟫_ℝ * g v := by
    rw [real_inner_comm (Y v) (First.phi g f v),mul_comm,← real_inner_smul_right,
      ← shifted_gradient (hs.differentiable le_rfl) h.diff t.pos h.profile.pos v,
      inner_sub_right,real_inner_smul_right,mul_comm (g v)]
  simp_rw [e₁,e₂]
  refine ⟨ht.sub' iw,it.sub' iv,?_⟩
  rw [integral_sub ht iw,integral_sub it iv,et,ew]

private lemma fixed_response_second (h : State l L G H f P R A) (t : Observable P f g φ D) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Integrable (fun v => ‖response μ φ v‖^2 * g v) := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  obtain ⟨hi,hb⟩ := fixed_budget t h
  have hv := (eval_integral hi (firstIndex h.positive)).symm.trans_le (hb.plain _)
  have hs := h.profile.toPositiveDensity
  have hu : (∫ v, g v + f v) = 2 := by
    rw [integral_add t.int hs.integrable,t.mass,hs.mass]; norm_num
  have ht := (mode_moment h.lower h.upper h.profile t.cont.measurable hi hv
    (fun v => add_nonneg (t.pos v) (hs.pos v).le) (t.int.add'' hs.integrable)
    hu t.cost_int t.bound).1
  have hm := (response_measurable (μ := μ) t.cont.measurable).norm.pow_const 2
  refine ht.mono' (hm.aestronglyMeasurable.mul t.int.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (t.pos v))]
  refine mul_le_mul ?_ (le_add_of_nonneg_right (hs.pos v).le) (t.pos v) (sq_nonneg _)
  rw [modeResponse,pullback_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma fixed_response_action (h : State l L G H f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hs : ContDiff ℝ 1 g) (hb : Integrable (fun v => bracket v^8 * g v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let φ := First.phi g f
    Integrable (fun V => responseTerm μ φ (shiftScore f A) V * P V) ∧
    (∫ V, responseTerm μ φ (shiftScore f A) V * P V) =
      N * localForm μ (g+f) φ := by
  intro μ φ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  have ht (i) := fixed_shifted_pair h t hs hb (response_measurable (μ := μ) t.cont.measurable)
    (fixed_response_second h t) i
  simp only [responseTerm,sum_mul]
  refine ⟨integrable_finset_sum _ fun i _ => (ht i).1,?_⟩
  rw [integral_finset_sum _ fun i _ => (ht i).1]
  have he (i) : (∫ V, ⟪shiftScore f A V i,response μ φ (V i)⟫_ℝ * P V) =
      localForm μ (g+f) φ := (ht i).2.2
  trans ∑ _i : Fin N, localForm μ (g+f) φ
  · exact sum_congr rfl fun i _ => he i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

private lemma fixed_metric_mean (h : State l L G H f P R A) (t : Observable P f g φ D) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Integrable (fun v => ‖φ v‖) μ ∧ (∫ v, ‖φ v‖ ∂μ) ≤ √D * √(bracketCost l L 3) := by
  intro μ
  obtain ⟨hi,hb⟩ := fixed_budget t h
  have hv := (eval_integral hi (firstIndex h.positive)).symm.trans_le (hb.plain _)
  obtain ⟨hj,hk⟩ := bracket_power h.lower h.upper h.profile (by decide : 0 < 3)
  have hw (v) : 0 ≤ cost φ v ∧ 0 ≤ bracket v ^ 3 ∧ ‖φ v‖ ^ 2 ≤ cost φ v * bracket v ^ 3 :=
    ⟨metricSq_nonneg _ _,pow_nonneg (bracket_pos _).le _,(Cross.metric_major v _).trans_eq
      (mul_comm _ _)⟩
  obtain ⟨hi',he⟩ := cauchy hi t.cont.norm.aemeasurable hj hw hv hk
  exact ⟨hi',(le_abs_self _).trans he⟩

private lemma fixed_column_zero (h : State l L G H f P R A) (t : Observable P f g φ D) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Measurable (column μ f φ) ∧ Integrable (fun w => column μ f φ w * f w) ∧
    (∫ w, column μ f φ w * f w) = 0 := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  have hi := (fixed_metric_mean h t).1
  have hj := (bracket_power h.lower h.upper h.profile (by decide : 0 < 2)).1
  let T := Skew.transport f φ
  let U := Skew.row μ T
  have hm : Measurable U := Skew.measurable_row μ (Skew.measurable_transport h.flux t.cont)
  have hu : Integrable U (μ.prod μ) := by
    have hk := (hi.const_mul (3 * G + 5 * H)).mul_prod
      (hj.add'' (integrable_const (μ := μ) (∫ y, bracket y^2 ∂μ)))
    exact hk.mono' hm.aestronglyMeasurable
      (ae_of_all _ fun z => Skew.norm_row h.flux hj φ z.1 z.2)
  refine ⟨(hm.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable,
    (integrable_law_iff h.profile.toPositiveDensity).mp hu.integral_prod_right,?_⟩
  rw [← h.profile.toPositiveDensity.integral_law]
  change (∫ w, ∫ v, U (v,w) ∂μ ∂μ) = 0
  rw [← integral_integral_swap (f := fun v w => U (v,w)) hu]
  have he (v) : (∫ w, U (v,w) ∂μ) = 0 := by
    simp only [U,Skew.row,T]
    rw [integral_sub (Skew.integrable_transport (μ := μ) h.flux t.cont hj v) (integrable_const _)]
    simp
  simp only [he,integral_zero]

private lemma fixed_column_le (h : State l L G H f P R A) (t : Observable P f g φ D) (w : Velocity) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    ‖column μ f φ w‖ ≤ colCost l L G H * √D * bracket w^2 := by
  intro μ
  obtain ⟨hi,ha⟩ := fixed_metric_mean h t
  obtain ⟨hj,hb⟩ := bracket_power h.lower h.upper h.profile (by decide : 0 < 2)
  have hp := h.flux.gradient_nonneg
  have hq := h.flux.hessian_nonneg
  have hk : 0 ≤ (∫ y, bracket y^2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  have ht : bracket w^2 + (∫ y, bracket y^2 ∂μ) ≤
      (1+bracketCost l L 2)*bracket w^2 := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (hb.trans (le_mul_of_one_le_right (hk.trans hb)
      (one_le_pow₀ (bracket_ge_one _))))
  unfold Balance.column
  refine (norm_integral_le_of_norm_le ((hi.const_mul (3*G+5*H)).mul_const
    (bracket w^2 + ∫ y, bracket y^2 ∂μ)) (ae_of_all μ fun v =>
      Skew.norm_row h.flux hj φ v w)).trans ?_
  rw [integral_mul_const,integral_const_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) ht
    (by positivity) (by positivity)).trans_eq (by unfold colCost; ring)

private lemma fixed_drift_eq (h : State l L G H f P R A) (φ : Velocity → Velocity) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Balance.drift μ f φ = fun v => ⟪φ v,meanFlux f v⟫_ℝ := by
  intro μ
  funext v
  have hi := h.flux.weighted_integrable (h.profile.fluxWeight h.lower h.upper) v
  have he : (∫ w, ⟪φ v,f w • collisionFlux f v w⟫_ℝ) = ⟪φ v,meanFlux f v⟫_ℝ :=
    (innerSL ℝ (φ v)).integral_comp_comm hi
  rw [Balance.drift,← he,h.profile.toPositiveDensity.integral_law]
  simp only [Skew.transport,real_inner_smul_right,mul_comm]

private lemma fixed_sumLabel_action (h : State l L G H f P R A) (t : Observable P f g φ D)
    {b : Velocity → ℝ} (hm : Measurable b) (hi : Integrable (fun v => b v * g v)) :
    Integrable (fun V => sumLabel b V * P V) ∧
    (∫ V, sumLabel b V * P V) = N * ∫ v, b v * g v := by
  have ht := First.label_moment h.positive h.int h.pair.nonneg h.symm t.marginal hm hi
  simp only [sumLabel,sum_mul]
  refine ⟨integrable_finset_sum _ fun i _ => (ht i).1,?_⟩
  rw [integral_finset_sum _ fun i _ => (ht i).1]
  trans ∑ _i : Fin N, ∫ v, b v * g v
  · exact sum_congr rfl fun i _ => (ht i).2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

private lemma fixed_reference_identity (h : State l L G H f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hy : ∀ v, Y v = f v • (meanFlux f v + X v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let φ := First.phi g f
    Integrable (fun v => Balance.drift μ f φ v * g v) →
    Integrable (fun v => ⟪φ v,X v⟫_ℝ * g v) →
    First.referenceRate Y (First.theta g f) =
      (∫ v, Balance.drift μ f φ v * g v) + (∫ v, ⟪φ v,X v⟫_ℝ * g v) := by
  intro μ φ hd hx
  have he (v) : ⟪gradient (First.theta g f) v,Y v⟫_ℝ =
      -(Balance.drift μ f φ v * g v + ⟪φ v,X v⟫_ℝ * g v) := by
    rw [hy,First.gradient_theta hg hf t.pos h.profile.pos,real_inner_smul_right,
      real_inner_smul_left,inner_add_right,fixed_drift_eq h]
    have hp := h.profile.pos v
    unfold φ
    field_simp
  simp_rw [First.referenceRate,he]
  rw [integral_neg,neg_neg,integral_add hd hx]

end FengWangKac.Sharp.Manuscript.Fixed

namespace FengWangKac.Sharp.Manuscript.Fixed
open Balance DualFlux Finset
open scoped ContDiff InnerProductSpace

variable {N : ℕ} {l L G H D B : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}

/-- The centered balance, using the product reference
with one-particle density f. The column is centered under that law.
The common factor (N-1)/N applies only to the first three terms. -/
def rate (P : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (g f : Velocity → ℝ) (X : Velocity → Velocity) : ℝ :=
  let μ := weighted volume f
  let φ := First.phi g f
  let Z := centeredTerms μ f φ (shiftScore f A)
  (-Balance.scale N) * ((∫ V, Z V * P V) / N + localForm μ (g+f) φ +
    (∫ v, column μ f φ v * (g v - f v))) +
    (∫ v, ⟪φ v,meanFlux f v⟫_ℝ * g v) / N + (∫ v, ⟪φ v,X v⟫_ℝ * g v)

/-- All spatial integrals in the rate exist as Lebesgue integrals. -/
def AdmissibleTerms (P : Configuration N → ℝ) (A : Configuration N → Configuration N)
    (g f : Velocity → ℝ) (X : Velocity → Velocity) : Prop :=
  let μ := weighted volume f
  let φ := First.phi g f
  let Z := centeredTerms μ f φ (shiftScore f A)
  Integrable (fun V => Z V * P V) ∧
  Integrable (fun v => ⟪φ v,response μ φ v⟫_ℝ * (g v + f v)) ∧
  Integrable (fun v => column μ f φ v * (g v - f v)) ∧
  Integrable (fun v => ⟪φ v,meanFlux f v⟫_ℝ * g v) ∧
  Integrable (fun v => ⟪φ v,X v⟫_ℝ * g v)

private lemma fixed_column_int (h : State l L G H f P R A) (t : Observable P f g φ D)
    (hb : Integrable (fun v => bracket v^8 * g v)) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Integrable (fun w => column μ f φ w * g w) := by
  intro μ
  have hb' := Skew.bracket_small_power (by decide : 2 ≤ 8) t.int t.pos hb
  have hc := (fixed_column_zero h t).1
  refine (hb'.const_mul (colCost l L G H * √D)).mono'
    (hc.aestronglyMeasurable.mul t.int.aestronglyMeasurable) ?_
  filter_upwards with w
  rw [norm_mul,Real.norm_of_nonneg (t.pos w),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fixed_column_le h t w) (t.pos w)

private lemma bounded_action (t : Observable P f g φ D)
    (hm : Measurable Y) (hb : ∀ v, ‖Y v‖ ≤ B) :
    Integrable (fun v => ⟪φ v,Y v⟫_ℝ * g v) := by
  have hi : Integrable (fun v => ‖φ v‖^2 * g v) := by
    refine (t.int.add'' t.fourth).mono' ((t.cont.norm.pow 2).aestronglyMeasurable.mul
      t.int.aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (t.pos v)),← one_add_mul]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [sq_nonneg (‖φ v‖^2 - 1),sq_nonneg ‖φ v‖]) (t.pos v)
  refine square_pair t.int (ae_of_all _ t.pos) t.cont.aemeasurable hm.aemeasurable hi ?_
  refine (t.int.const_mul (B^2)).mono'
    ((hm.norm.pow_const 2).aestronglyMeasurable.mul t.int.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (t.pos v))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb v) _) (t.pos v)

/-- At fixed count the integrable majorant for the uncentered pairing
uses just the fourth moment and inverse-square separation. -/
private lemma fixed_frozen (h : State l L G H f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hm : AEMeasurable A volume) (hd : Integrable (dissipationDensity P A))
    (hk : ∀ i j : Fin N, i ≠ j → Integrable (fun V => ‖V i - V j‖⁻¹ ^ 2 * P V) ∧
      (∫ V, ‖V i - V j‖⁻¹ ^ 2 * P V) ≤ B) :
    Integrable (fun V => frozenPairing (First.weight (First.psi g f)) V (A V) * P V) := by
  let W (v) := ‖First.phi g f v‖^4
  have hw (v) : ‖gradient (First.psi g f) v‖^4 ≤ W v := by
    rw [First.gradient_psi (hg.differentiable (by simp)) h.diff t.pos h.profile.pos]
  have hi := (First.particle_moment h.positive h.int h.pair.nonneg h.symm t.marginal
    (t.cont.norm.pow 4).measurable t.fourth le_rfl hk).1
  refine ((hd.const_mul (N:ℝ)).add'' hi).mono' (First.frozen_measurable h.int hm
    (First.psi_smooth hg hf t.pos h.profile.pos)) ?_
  filter_upwards [h.pair.nonneg] with V hv
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv]
  refine (mul_le_mul_of_nonneg_right (First.frozen_bound hw V (A V)) hv).trans_eq ?_
  rw [dissipationDensity,mul_div_cancel₀ _ (by exact_mod_cast h.positive.ne' : (N:ℝ) ≠ 0),add_mul]

end FengWangKac.Sharp.Manuscript.Fixed

namespace FengWangKac.Sharp.Manuscript.Fixed
open Balance DualFlux Finset
open scoped ContDiff InnerProductSpace

variable {N : ℕ} {l L G H D B : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {X Y : Velocity → Velocity}

private lemma centered_at_count (h : State l L G H f P R A)
    (t : Observable P f g (First.phi g f) D)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hb : Integrable (fun v => bracket v^8 * g v))
    (hy : ∀ v, Y v = f v • (meanFlux f v + X v))
    (mx : Measurable X) (by' : ∀ v, ‖Y v‖ ≤ f v * B)
    (hp : Integrable (fun V => frozenPairing (First.weight (First.psi g f)) V (A V) * P V)) :
    AdmissibleTerms P A g f X ∧ First.entropyRate P A g f Y = rate P A g f X := by
  let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  let φ := First.phi g f
  let Z := centeredTerms μ f φ (shiftScore f A)
  have h₁ := hg.of_le (by simp : (1:WithTop ℕ∞) ≤ ↑(⊤:ℕ∞))
  have mh := (h.profile.meanFlux_regular h.lower h.upper (hf.of_le
    (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))) h.flux).continuous
  have bh (v) : ‖meanFlux f v‖ ≤ meanCost l L G H :=
    h.flux.weighted_norm (h.profile.fluxWeight h.lower h.upper) v
  have ix := bounded_action t mx (B := B + meanCost l L G H) (fun v => by
    have hu := by' v
    rw [hy,norm_smul,Real.norm_of_nonneg (h.profile.pos _).le] at hu
    have hu' := (mul_le_mul_iff_right₀ (h.profile.pos v)).mp hu
    have hw := norm_sub_le (meanFlux f v + X v) (meanFlux f v)
    rw [add_sub_cancel_left] at hw
    exact hw.trans (add_le_add hu' (bh v)))
  have md : Measurable (Balance.drift μ f φ) := by
    rw [fixed_drift_eq h φ]
    exact (t.cont.inner mh).measurable
  have im := bounded_action t mh.measurable bh
  have id : Integrable (fun v => Balance.drift μ f φ v * g v) := by
    rw [fixed_drift_eq h φ]
    exact im
  obtain ⟨mc,ic₀,ec⟩ := fixed_column_zero h t
  have ic := fixed_column_int h t hb
  have ic' : Integrable (fun v => column μ f φ v * (g v - f v)) := by
    simpa only [mul_sub] using ic.sub' ic₀
  have hc : (∫ v, column μ f φ v * (g v - f v)) = ∫ v, column μ f φ v * g v := by
    simp only [mul_sub]
    rw [integral_sub ic ic₀,ec,sub_zero]
  obtain ⟨ia,ea⟩ := fixed_response_action h t h₁ hb
  have il := (fixed_shifted_pair h t h₁ hb (response_measurable (μ := μ) t.cont.measurable)
    (fixed_response_second h t) (firstIndex h.positive)).2.1
  obtain ⟨iy,ey⟩ := fixed_sumLabel_action h t md id
  obtain ⟨iw,ew⟩ := fixed_sumLabel_action h t mc ic
  have he : gradient (First.psi g f) = φ :=
    First.gradient_psi (h₁.differentiable le_rfl) h.diff t.pos h.profile.pos
  have hs : Balance.scale N ≠ 0 := by
    have : 0 < N-1 := by have := h.two; omega
    have := h.positive
    unfold Balance.scale
    positivity
  have iz : Integrable (fun V => Z V * P V) := by
    refine ((((hp.const_mul (Balance.scale N)⁻¹).sub' iw).sub' iy).sub' ia).congr ?_
    filter_upwards with V
    rw [decompose h.two μ f he A,mul_assoc (Balance.scale N),inv_mul_cancel_left₀ hs]
    unfold Z
    ring
  refine ⟨⟨iz,il,ic',im,ix⟩,?_⟩
  have hw : First.weakRate P A (First.psi g f) =
      -Balance.scale N * ((∫ V, Z V * P V) / N + localForm μ (g+f) φ +
        (∫ v, Balance.drift μ f φ v * g v) + (∫ v, column μ f φ v * g v)) := by
    rw [First.weakRate,First.signedRate]
    simp_rw [decompose h.two μ f he A,mul_assoc (Balance.scale N),add_mul]
    rw [integral_const_mul,integral_add ((iz.add'' ia).add'' iy) iw,
      integral_add (iz.add'' ia) iy,integral_add iz ia,ea,ey,ew]
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast h.positive.ne'
    field_simp
    rfl
  have hr := fixed_reference_identity h t hg hf hy id ix
  rw [First.entropyRate,hw,hr]
  unfold rate
  dsimp only
  change _ = -Balance.scale N * ((∫ V, Z V * P V) / N + localForm μ (g+f) φ +
    (∫ v, column μ f φ v * (g v - f v))) + (∫ v, ⟪φ v,meanFlux f v⟫_ℝ * g v) / N +
    (∫ v, ⟪φ v,X v⟫_ℝ * g v)
  rw [hc,scale_eq h.positive,fixed_drift_eq h φ]
  ring

end FengWangKac.Sharp.Manuscript.Fixed

namespace FengWangKac.Sharp.Manuscript.Fixed
open First Cross DualFlux Balance
open scoped ContDiff InnerProductSpace

variable {N : ℕ} {hn : 1 ≤ N} {l L G H p M h T : ℝ}
  {u g : ℝ → Velocity → ℝ} {P : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N}

/-- No lower bound on the number of particles apart from the existence
of a pair is used to center the rate. -/
theorem centered_almost_everywhere (h₂ : 2 ≤ N)
    (e : Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T)
    (d₀ : PowerData l L G H u) (hc₀ : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (z : Slice (lowerScale l L) (upperScale l L) (2*G) (curvatureScale G H) (smooth h (u 0)))
    (hp : 1 < p) (hM : 0 < M) (ha : AllPowers u T p M)
    (hh : 0 < h) (hh' : h ≤ 1) (hr : (N:ℝ) * h^2 ≤ 1) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      AdmissibleTerms (P t) (A t) (g t) (smooth h (u t)) (fluxError h (u t)) ∧
      smoothedRate P A g u h t = Fixed.rate (P t) (A t) (g t) (smooth h (u t)) (fluxError h (u t)) := by
  obtain ⟨hl,hL,_,_⟩ := common_constants d₀.lower d₀.upper hp hM
  obtain ⟨_,data⟩ := sample_test_data e d₀ hc₀ hp hM ha hh hh' hr
  have hz := z.regular.of_le (by simp : (1 : WithTop ℕ∞) ≤ 1+1)
  obtain ⟨K,_,hK⟩ := First.singular_bound (lt_min z.lower zero_lt_one)
    (envelopeCost (lowerScale l L) (upperScale l L)) N
  filter_upwards [ae_restrict_mem measurableSet_Ioc,e.scores.spatial] with t ht hA
  have ht' := Ioc_subset_Icc_self ht
  have y := d₀.smoothed hh hh' t ht.1
  have hf := e.spatial.smooth t ht'.1
  have hg := e.regular.smooth t ht'.1
  have he := e.regular.repr t ht'.1
  obtain ⟨ig,hg',_⟩ := e.data t ht'.1
  have w := e.transfer t ht'.1
  obtain ⟨_,j⟩ := data t ht'
  have hv := uniform_particle hl hL z.profile hz z.flux hn e.scores.weak e.initial ht'.1
  have hb := Skew.bracket_small_power (by decide : 2 ≤ 8) ig hg' j.velocity
  obtain ⟨R,hR⟩ := DualFlux.likelihood_exists w.pair y.profile.toPositiveDensity
  obtain ⟨ma,ia⟩ := shifted_square w hA.1 ⟨_,sqrt_nonneg _,hv⟩ y.flux hn he hb
  have st : State (lowerScale l L) (upperScale l L) (2*G) (curvatureScale G H)
      (smooth h (u t)) (P t) R (A t) :=
    ⟨h₂,hl,hL,y.profile,y.diff,y.flux,w.pair,w.exchangeable,hR,hA.1,ma,ia⟩
  have env := solution_envelope z.lower z.upper z.profile z.diff.continuous hn
    e.scores.weak e.initial ht'.1
  have hp' := fixed_frozen st j.obs hg hf (env.score_measurable hA.1) hA.2 (hK env)
  have mx := (error_estimate (d₀.slice t ht.1) hh hh' hn hr).1
  have hY (v) : refFlux h u t v = smooth h (u t) v •
      (meanFlux (smooth h (u t)) v + fluxError h (u t) v) := by
    rw [smul_add,(d₀.slice t ht.1).flux_error_eq hh hh']
    exact (add_sub_cancel _ _).symm
  exact centered_at_count st j.obs hg hf j.velocity hY mx (weak_flux_norm d₀ h ht.1) hp'

end FengWangKac.Sharp.Manuscript.Fixed
namespace FengWangKac.Sharp.Manuscript
open First

variable {L J K T : ℝ}

/-- Section 12 for the mollified Sobolev class at every count n ≥ 2.
All five spatial pairings are integrable separately almost everywhere
in time. The whole centered expression is integrable in time. -/
theorem centered_chain_of_sobolev
    (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ p ∈ Ioo (1:ℝ) 2, ∃ M > (0:ℝ),
    ∀ u, SobolevData L J K (u 0) → SobolevFlow (u 0) u →
    AllPowers u T p M ∧
    ∀ {n : ℕ} (hn : 1 ≤ n) {h : ℝ}, 2 ≤ n → 0 < h → h ≤ 1 → (n:ℝ)*h^2 ≤ 1 →
    ∀ {P : ℝ → Configuration n → ℝ}, IsWeakKacSolution P →
      P 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
      ∃ A g, Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T ∧
        GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t)))
          (fun t => shiftScore (smooth h (u t)) (A t)) T p M ∧
        (∀ᵐ t ∂volume.restrict (Ioc 0 T), Fixed.AdmissibleTerms (P t) (A t) (g t)
          (smooth h (u t)) (fluxError h (u t))) ∧
        (let r := fun t => Fixed.rate (P t) (A t) (g t) (smooth h (u t)) (fluxError h (u t))
         IntervalIntegrable r volume 0 T ∧
         ∀ t ∈ Icc 0 T, entropy (g t) (smooth h (u t)) - entropy (g 0) (smooth h (u 0)) =
           ∫ s in (0:ℝ)..t, r s) := by
  obtain ⟨l,_,U,_,G,_,H,_,hd⟩ := power_data_of_control (SobolevData.bounds hL hJ hK)
  obtain ⟨p,hp,M,hM,hchain⟩ := exact_first_chain_of_sobolev hL hJ hK hT
  refine ⟨p,hp,M,hM,?_⟩
  intro u hi hu
  obtain ⟨hall,hstart⟩ := hchain u hi hu
  refine ⟨hall,?_⟩
  intro n hn h h₂ hh hh' hr P hw h₀
  obtain ⟨A,g,e,hpower,hint,heq⟩ := hstart hn hh hh' hr hw h₀
  have hv := hu.complete
  have hf : Continuous (u 0) :=
    hv.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  have ht (v) : ContinuousOn (fun t => u t v) (Ici 0) :=
    hv.joint.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hz =>
      ⟨hz,mem_univ _⟩
  have ha₀ := hi.control hf hL hJ hK
  have d₀ := hd u ha₀ hv.trajectory hv.smooth hv.norms
  obtain ⟨σ,hσ⟩ := hv.trajectory.exists_frame
  have hgrad := hσ.gradient_continuous_of_local_norms ha₀ hv.smooth hv.norms
  have z := d₀.averaged ht hgrad hh hh' 0 le_rfl
  have hc := Fixed.centered_almost_everywhere h₂ e d₀ ht z hp.1 hM hall hh hh' hr
  let r := fun t => Fixed.rate (P t) (A t) (g t) (smooth h (u t)) (fluxError h (u t))
  have hr' : smoothedRate P A g u h =ᵐ[volume.restrict (Ioc 0 T)] r :=
    hc.mono fun _ hs => hs.2
  refine ⟨A,g,e,hpower,hc.mono fun _ hs => hs.1,hint.congr_ae ?_,fun t ht => (heq t ht).trans ?_⟩
  · rw [uIoc_of_le hT]
    exact hr'
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hr')

end FengWangKac.Sharp.Manuscript

open Lean

run_cmd do
  let names : Array Name := #[
    ``FengWangKac.Sharp.Manuscript.shifted_bounds,
    ``FengWangKac.Sharp.Manuscript.first_entropy_comparison,
    ``FengWangKac.Sharp.Manuscript.compact_chain_eq,
    ``FengWangKac.Sharp.Manuscript.first_chain_eq,
    ``FengWangKac.Sharp.Manuscript.first_chain_from_solution,
    ``FengWangKac.Sharp.Manuscript.exact_first_chain_of_sobolev,
    ``FengWangKac.Sharp.Manuscript.Trace.differences,
    ``FengWangKac.Sharp.Manuscript.measurable_action,
    ``FengWangKac.Sharp.Manuscript.comparison_with_action,
    ``FengWangKac.Sharp.Manuscript.smoothed_action_of_sobolev,
    ``FengWangKac.Sharp.Manuscript.direct_rates_of_sobolev,
    ``FengWangKac.Sharp.Manuscript.direct_rates_from_law,
    ``FengWangKac.Sharp.Manuscript.empirical_bound,
    ``FengWangKac.Sharp.Manuscript.direct_rates_all_horizons,
    ``FengWangKac.Sharp.Manuscript.gaussian_block_lower,
    ``FengWangKac.Sharp.Manuscript.simultaneous_entropy_bounds,
    ``FengWangKac.Sharp.Manuscript.second_moment_eq,
    ``FengWangKac.Sharp.Manuscript.reciprocal_gap,
    ``FengWangKac.Sharp.Manuscript.entropy_with_time_factor,
    ``FengWangKac.Sharp.Manuscript.control_of_sobolev,
    ``FengWangKac.Sharp.Manuscript.singular_source_of_sobolev,
    ``FengWangKac.Sharp.Manuscript.short_time_of_sobolev,
    ``FengWangKac.Sharp.Manuscript.angular_trace_eq,
    ``FengWangKac.Sharp.Manuscript.Fixed.centered_almost_everywhere,
    ``FengWangKac.Sharp.Manuscript.centered_chain_of_sobolev
  ]
  let env ← getEnv
  for name in names do
    unless (`FengWangKac).isPrefixOf name do
      throwError "Unexpected namespace for {name}"
    unless wasOriginallyTheorem env name do
      throwError "The expected theorem {name} was not found"
  let endpoints := #[
    (``FengWangKac.Sharp.Manuscript.direct_rates_from_law, ``FengWangKac.Sharp.local_from_law),
    (``FengWangKac.Sharp.Manuscript.direct_rates_all_horizons, ``FengWangKac.Sharp.rates_from_law)
  ]
  for (direct, original) in endpoints do
    let a ← getConstInfo direct
    let b ← getConstInfo original
    unless a.type == b.type do
      throwError "Statement mismatch between {direct} and {original}"
  logInfo m!"Matched both direct proofs to the original theorem types"
  let visit : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, result) := (visit.run env).run {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in result.axioms do
    unless allowed.contains axiomName do
      throwError "Unexpected axiom dependency {axiomName}"
  logInfo m!"Checked {names.size} supplementary results with dependencies {result.axioms}"
