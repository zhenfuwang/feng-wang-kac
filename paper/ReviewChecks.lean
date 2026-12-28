import FengWangKac.SharpFirstChain
import FengWangKac.SharpFirstRealization
import FengWangKac.SharpSobolevCommon
import FengWangKac.SharpSobolevSmoothing
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Lean.Util.CollectAxioms

/-!
# Supplementary checks for the Kac–Landau manuscript

Run with `lake env lean paper/ReviewChecks.lean` from the project root.
We use the definitions of the main formalization. In Section 12 the
manuscript compares the original and shifted entropies with factor four.
Here the comparison includes the zero-density endpoint and is integrated
for the actual first marginal.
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
  intro u hi hu n hn h hh hh' hr P hw h₀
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

open Lean

run_cmd do
  let names : Array Name := #[
    ``FengWangKac.Sharp.Manuscript.shifted_bounds,
    ``FengWangKac.Sharp.Manuscript.first_entropy_comparison,
    ``FengWangKac.Sharp.Manuscript.compact_chain_eq,
    ``FengWangKac.Sharp.Manuscript.first_chain_eq,
    ``FengWangKac.Sharp.Manuscript.first_chain_from_solution,
    ``FengWangKac.Sharp.Manuscript.exact_first_chain_of_sobolev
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
