import FengWangKac.KacReciprocalBounds
import FengWangKac.KacRound
import FengWangKac.KacLocalPrimitive

/-!
# A time identity for the bounded reciprocal entropy

Compact tests separated from the collision set admit a uniform bound
on the mollified generator for each sufficiently small radius. Combined
with the bounded derivative of the entropy, this suffices for a chain
rule starting at time zero for every nonnegative weak probability density.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace FengWangKac

variable {N n : ℕ} {K L : Set (Configuration N)}
  {χ : Configuration N → ℝ} {F : ℝ → Configuration N → ℝ}

theorem localReciprocal_eq_on (hs : Function.support χ ⊆ K) (f : Configuration N → ℝ) :
    localReciprocal χ f = ∫ V in K, χ V * reciprocal (f V) := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro V hv
  rw [show χ V = 0 from by_contra fun h => hv (hs h), zero_mul]

/-- A bounded entropy admits endpoint convergence even when the original
density has no positive lower bound and no finite logarithmic entropy. -/
theorem localReciprocal_roundMollify_tendsto {f : Configuration N → ℝ}
    (hi : Integrable f) (hp : ∀ᵐ V ∂volume, 0 ≤ f V) (hχ : Continuous χ)
    (hk : HasCompactSupport χ) :
    Tendsto (fun n => localReciprocal χ (roundMollify n f)) atTop (𝓝 (localReciprocal χ f)) := by
  unfold localReciprocal
  refine tendsto_integral_of_dominated_convergence (fun V => ‖χ V‖) ?_
    (hχ.integrable_of_hasCompactSupport hk).norm ?_ ?_
  · intro n
    have hc : Continuous (fun V => reciprocal (roundMollify n f V)) :=
      continuousOn_reciprocal.comp_continuous
        (roundMollify_smooth hi.locallyIntegrable n).continuous (roundMollify_nonneg hp n)
    exact (hχ.mul hc).aestronglyMeasurable
  · intro n
    filter_upwards with V
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]
      exact abs_reciprocal_le_one (roundMollify_nonneg hp n V))
  · filter_upwards [roundMollify_ae_tendsto hi.locallyIntegrable, hp] with V hv hv'
    exact tendsto_const_nhds.mul ((hasDerivAt_reciprocal hv').continuousAt.tendsto.comp hv)

theorem IsWeakKacSolution.localReciprocal_round_mollified (hF : IsWeakKacSolution F)
    (hχ : Continuous χ) (hk : Function.support χ ⊆ K)
    (hK : IsCompact K) (hL : IsCompact L) (hd : ∀ W ∈ L, Function.Injective W)
    (hs : ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    IntervalIntegrable (fun s => ∫ V, χ V * reciprocalSlope (roundMollify n (F s) V) *
      roundMollifiedRate n (F s) V) volume r t ∧
    (∫ s in r..t, ∫ V, χ V * reciprocalSlope (roundMollify n (F s) V) *
      roundMollifiedRate n (F s) V) =
      localReciprocal χ (roundMollify n (F t)) - localReciprocal χ (roundMollify n (F r)) := by
  obtain ⟨B,hB,hb⟩ := KacRound.rate_on_compact hK hL hd hs
  let P := fun s => roundMollify n (F s)
  let D := fun s => roundMollifiedRate n (F s)
  let X := fun s V => χ V * reciprocal (P s V)
  let Y := fun s V => χ V * reciprocalSlope (P s V) * D s V
  have hq : (fun s => ∫ V, χ V * reciprocalSlope (roundMollify n (F s) V) *
      roundMollifiedRate n (F s) V) = fun s => ∫ V in K, Y s V := by
    funext s
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro V hv
    simp [Y, show χ V = 0 from by_contra fun h => hv (hk h)]
  rw [hq, localReciprocal_eq_on hk, localReciprocal_eq_on hk]
  have hi (s) (h : s ∈ Icc r t) := hr.trans h.1
  have hx (s) (h : s ∈ Icc r t) : Continuous (P s) :=
    (roundMollify_smooth (hF.integrable (hi _ h)).locallyIntegrable n).continuous
  have hp (s) (h : s ∈ Icc r t) (V) : 0 ≤ P s V :=
    roundMollify_nonneg (hF.nonneg s (hi _ h)) n V
  have hy (s) (h : s ∈ Icc r t) : ContinuousOn (D s) K ∧ ∀ V ∈ K, ‖D s V‖ ≤ B :=
    hb _ (hF.integrable (hi _ h)) (hF.nonneg s (hi _ h)) (hF.mass s (hi _ h))
  have ht := hr.trans hrt
  have hsub : Icc r t ⊆ Icc 0 t := Icc_subset_Icc_left hr
  have hxt (V) : ContinuousOn (fun s => P s V) (Icc r t) :=
    (hF.continuous_roundMollify_time n V ht).mono hsub
  have hsep (V) (hv : V ∈ K) : ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → Function.Injective W :=
    fun W hw => hd W (hs V hv W hw)
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
  refine KacBump.compact_primitive (X := X) (Y := Y) (B := |R|) (D := |R| * B)
    hK hrt ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s h
    exact (hχ.mul (continuousOn_reciprocal.comp_continuous (hx s h) (hp s h))).continuousOn
  · intro s h
    exact (hχ.mul (continuousOn_reciprocalSlope.comp_continuous (hx s h) (hp s h))).continuousOn.mul
      (hy s h).1
  · intro V _
    exact continuousOn_const.mul (continuousOn_reciprocal.comp (hxt V) (fun s h => hp s h V))
  · intro V hv
    exact (continuousOn_const.mul (continuousOn_reciprocalSlope.comp (hxt V)
      (fun s h => hp s h V))).mul
      ((hF.continuous_roundMollifiedRate_time (hsep V hv) ht).mono hsub)
  · intro V hv s h
    have hder := hF.hasDerivAt_roundMollify_time (hsep V hv) (hr.trans_lt h.1)
    have hm := (hasDerivAt_reciprocal (hp s (Ioo_subset_Icc_self h) V)).comp s hder
    simpa only [X, Y, P, D, Function.comp_def, mul_assoc] using hm.const_mul (χ V)
  · intro s h V hv
    unfold X
    rw [norm_mul, Real.norm_eq_abs (reciprocal _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_reciprocal_le_one (hp s h V))).trans
      ((hR V hv).trans (le_abs_self _))
  · intro s h V hv
    unfold Y
    rw [norm_mul, norm_mul, Real.norm_eq_abs (reciprocalSlope _)]
    refine mul_le_mul ?_ ((hy s h).2 V hv) (norm_nonneg _) (abs_nonneg _)
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_reciprocalSlope_le_one (hp s h V))).trans
      ((hR V hv).trans (le_abs_self _))

/-- The normalized negative rate of the mollified reciprocal entropy has
a time integral converging to the normalized drop of the original entropy. -/
theorem IsWeakKacSolution.roundReciprocal_time (hF : IsWeakKacSolution F)
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hs : ∀ V ∈ tsupport χ, Function.Injective V)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    (∀ᶠ n : ℕ in atTop,
      IntervalIntegrable (fun s => roundReciprocalRate χ n (F s)) volume r t ∧
      (∫ s in r..t, roundReciprocalRate χ n (F s)) =
        (localReciprocal χ (roundMollify n (F r)) - localReciprocal χ (roundMollify n (F t))) / N) ∧
    Tendsto (fun n => ∫ s in r..t, roundReciprocalRate χ n (F s)) atTop
      (𝓝 ((localReciprocal χ (F r) - localReciprocal χ (F t)) / N)) := by
  have hK : IsCompact (tsupport χ) := hk
  obtain ⟨L,hL,_,hl,hu⟩ := exists_particle_buffer hK hs
  have hj (s) (h : 0 ≤ s) := localReciprocal_roundMollify_tendsto (hF.integrable h)
    (hF.nonneg s h) hχ.continuous hk
  have he : ∀ᶠ n : ℕ in atTop,
      IntervalIntegrable (fun s => roundReciprocalRate χ n (F s)) volume r t ∧
      (∫ s in r..t, roundReciprocalRate χ n (F s)) =
        (localReciprocal χ (roundMollify n (F r)) - localReciprocal χ (roundMollify n (F t))) / N := by
    filter_upwards [hu] with n hn
    obtain ⟨hi, hi'⟩ := hF.localReciprocal_round_mollified hχ.continuous (subset_tsupport χ)
      hK hL hl hn hr hrt
    refine ⟨hi.neg.div_const _, ?_⟩
    unfold roundReciprocalRate
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, hi', neg_sub]
  exact ⟨he, (((hj r hr).sub (hj t (hr.trans hrt))).div_const _).congr'
    (he.mono fun _ h => h.2.symm)⟩

end FengWangKac
