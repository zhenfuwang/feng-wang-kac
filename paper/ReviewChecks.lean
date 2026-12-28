import FengWangKac.SharpFirstChain
import FengWangKac.SharpFirstRealization
import FengWangKac.SharpSobolevCommon
import FengWangKac.SharpSobolevSmoothing
import FengWangKac.SharpSmoothedRate
import FengWangKac.SharpSmoothLocalRates
import FengWangKac.SharpSobolevLaw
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
the weak-data block bounds by the direct route in Section 14.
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
    ``FengWangKac.Sharp.Manuscript.direct_rates_from_law
  ]
  let env ← getEnv
  for name in names do
    unless (`FengWangKac).isPrefixOf name do
      throwError "Unexpected namespace for {name}"
    unless wasOriginallyTheorem env name do
      throwError "The expected theorem {name} was not found"
  let visit : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, result) := (visit.run env).run {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in result.axioms do
    unless allowed.contains axiomName do
      throwError "Unexpected axiom dependency {axiomName}"
  logInfo m!"Checked {names.size} supplementary results with dependencies {result.axioms}"
