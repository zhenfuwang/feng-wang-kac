import FengWangKac.KacRoundTimeRate
import FengWangKac.KacRoundBounds
import FengWangKac.KacLocalTime

/-!
# Time chain rule and endpoint limits for radial mollification

On compact sets separated from the diagonals the round mollifier has
a continuous time derivative. The two Gaussian envelopes keep its values
in a common compact subinterval of the positive half-line. Thus we can
integrate the chain rule before taking the limit at the two endpoints.
-/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {K L : Set (Configuration N)} {n : ℕ}
  {χ : Configuration N → ℝ} {F : ℝ → Configuration N → ℝ}

theorem IsWeakKacSolution.localEntropy_round_mollified (hF : IsWeakKacSolution F)
    (hχ : Continuous χ) (hk : Function.support χ ⊆ K)
    (hK : IsCompact K) (hL : IsCompact L) (hd : ∀ W ∈ L, Function.Injective W)
    (hs : ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L)
    {a C : ℝ} (ha : 0 < a)
    (hf : ∀ s, 0 ≤ s → ∀ V ∈ K, roundMollify n (F s) V ∈ Icc a C)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    IntervalIntegrable (fun s => ∫ V, χ V * (log (roundMollify n (F s) V) + 1) *
      roundMollifiedRate n (F s) V) volume r t ∧
    (∫ s in r..t, ∫ V, χ V * (log (roundMollify n (F s) V) + 1) * roundMollifiedRate n (F s) V) =
      localEntropy χ (roundMollify n (F t)) - localEntropy χ (roundMollify n (F r)) := by
  obtain ⟨B,hB,hb⟩ := KacRound.rate_on_compact hK hL hd hs
  let P := fun s => roundMollify n (F s)
  let D := fun s => roundMollifiedRate n (F s)
  let X := fun s V => χ V * (P s V * log (P s V))
  let Y := fun s V => χ V * (log (roundMollify n (F s) V) + 1) * D s V
  have hq : (fun s => ∫ V, χ V * (log (roundMollify n (F s) V) + 1) * roundMollifiedRate n (F s) V) =
      fun s => ∫ V in K, Y s V := by
    funext s
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro V hv
    simp [Y, show χ V = 0 from by_contra fun h => hv (hk h)]
  rw [hq,localEntropy_eq_on hk,localEntropy_eq_on hk]
  have hi (s) (hs' : s ∈ Icc r t) := hr.trans hs'.1
  have hx (s) (hs' : s ∈ Icc r t) : Continuous (P s) :=
    (roundMollify_smooth (hF.integrable (hi _ hs')).locallyIntegrable n).continuous
  have hp (s) (hs' : s ∈ Icc r t) (V) (hv : V ∈ K) : P s V ≠ 0 :=
    (ha.trans_le (hf s (hi _ hs') V hv).1).ne'
  have hy (s) (hs' : s ∈ Icc r t) : ContinuousOn (D s) K ∧ ∀ V ∈ K, ‖D s V‖ ≤ B :=
    hb _ (hF.integrable (hi _ hs')) (hF.nonneg s (hi _ hs')) (hF.mass s (hi _ hs'))
  have ht := hr.trans hrt
  have hsub : Icc r t ⊆ Icc 0 t := Icc_subset_Icc_left hr
  have hxt (V) : ContinuousOn (fun s => P s V) (Icc r t) :=
    (hF.continuous_roundMollify_time n V ht).mono hsub
  have hlt (V) (hv : V ∈ K) : ContinuousOn (fun s => log (P s V)) (Icc r t) :=
    (hxt V).log (fun s h => hp s h V hv)
  have hsep (V) (hv : V ∈ K) : ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → Function.Injective W :=
    fun W hw => hd W (hs V hv W hw)
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := C)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hl : ContinuousOn (fun x => log x + 1) (Icc a C) :=
    (continuousOn_id.log fun _ h => (ha.trans_le h.1).ne').add continuousOn_const
  obtain ⟨Q,hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hl
  refine KacBump.compact_primitive (X := X) (Y := Y) (B := |R| * |M|)
    (D := |R| * |Q| * B) hK hrt ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s h
    exact (hχ.mul (continuous_mul_log.comp (hx s h))).continuousOn
  · intro s h
    exact (hχ.continuousOn.mul (((hx s h).continuousOn.log (hp s h)).add
      continuousOn_const)).mul (hy s h).1
  · intro V hv
    exact continuousOn_const.mul ((hxt V).mul (hlt V hv))
  · intro V hv
    exact (continuousOn_const.mul ((hlt V hv).add continuousOn_const)).mul
      ((hF.continuous_roundMollifiedRate_time (hsep V hv) ht).mono hsub)
  · intro V hv s h
    have hder := hF.hasDerivAt_roundMollify_time (hsep V hv) (hr.trans_lt h.1)
    have hm := (Real.hasDerivAt_mul_log (hp s (Ioo_subset_Icc_self h) V hv)).comp s hder
    simpa only [X,Y,P,D,Function.comp_def,mul_assoc] using hm.const_mul (χ V)
  · intro s h V hv
    unfold X
    rw [norm_mul]
    exact mul_le_mul ((hR V hv).trans (le_abs_self _))
      ((hM _ (hf s (hi _ h) V hv)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  · intro s h V hv
    unfold Y
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul ((hR V hv).trans (le_abs_self _))
      ((hQ _ (hf s (hi _ h) V hv)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
      ((hy s h).2 V hv) (norm_nonneg _) (by positivity)

theorem localEntropy_roundMollify_tendsto {F : Configuration N → ℝ} (hi : Integrable F) (hχ : Continuous χ)
    (hs : Function.support χ ⊆ K) (hK : IsCompact K)
    {a C : ℝ} (hb : ∀ n, ∀ V ∈ K, roundMollify n F V ∈ Icc a C) :
    Tendsto (fun n => localEntropy χ (roundMollify n F)) atTop (𝓝 (localEntropy χ F)) := by
  simp_rw [localEntropy_eq_on hs]
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := C)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun V => ‖χ V‖ * M) ?_
    ((hχ.norm.continuousOn.integrableOn_compact hK).mul_const M) ?_ ?_
  · intro n
    exact (hχ.mul (continuous_mul_log.comp
      (roundMollify_smooth hi.locallyIntegrable n).continuous)).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem hK.measurableSet] with V hv
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ (hb n V hv)) (norm_nonneg _)
  · filter_upwards [ae_restrict_of_ae (roundMollify_ae_tendsto hi.locallyIntegrable)] with V hv
    exact tendsto_const_nhds.mul ((continuous_mul_log.tendsto _).comp hv)

/-- The radial approximation gives the normalized entropy drop as the
time integral of its negative entropy rate. The identity holds even
when the left endpoint is the initial time. -/
theorem IsWeakKacSolution.roundEntropy_time (hF : IsWeakKacSolution F)
    {C c D d : ℝ} (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (hb : ∀ s, 0 ≤ s → ∀ᵐ V ∂volume,
      d * exp (-D * energy V) ≤ F s V ∧ F s V ≤ C * exp (-c * energy V))
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hs : ∀ V ∈ tsupport χ, Function.Injective V)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    (∀ᶠ n : ℕ in atTop,
      IntervalIntegrable (fun s => roundEntropyRate χ n (F s)) volume r t ∧
      (∫ s in r..t, roundEntropyRate χ n (F s)) =
        (localEntropy χ (roundMollify n (F r)) - localEntropy χ (roundMollify n (F t))) / N) ∧
    Tendsto (fun n => ∫ s in r..t, roundEntropyRate χ n (F s)) atTop
      (𝓝 ((localEntropy χ (F r) - localEntropy χ (F t)) / N)) := by
  have hK : IsCompact (tsupport χ) := hk
  obtain ⟨L,hL,_,hl,hu⟩ := exists_particle_buffer hK hs
  obtain ⟨a,ha,hb'⟩ := roundMollify_compact_bounds hC hc hD hd hK
  have hf (s) (h : 0 ≤ s) := hb' _ (hF.integrable h) (hb s h)
  have hj (s) (h : 0 ≤ s) := localEntropy_roundMollify_tendsto (hF.integrable h)
    hχ.continuous (subset_tsupport χ) hK (hf s h)
  have he : ∀ᶠ n : ℕ in atTop,
      IntervalIntegrable (fun s => roundEntropyRate χ n (F s)) volume r t ∧
      (∫ s in r..t, roundEntropyRate χ n (F s)) =
        (localEntropy χ (roundMollify n (F r)) - localEntropy χ (roundMollify n (F t))) / N := by
    filter_upwards [hu] with n hn
    obtain ⟨hi, hi'⟩ := hF.localEntropy_round_mollified hχ.continuous (subset_tsupport χ)
      hK hL hl hn ha (fun s h => hf s h n) hr hrt
    refine ⟨hi.neg.div_const _, ?_⟩
    unfold roundEntropyRate
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, hi', neg_sub]
  exact ⟨he, (((hj r hr).sub (hj t (hr.trans hrt))).div_const _).congr'
    (he.mono fun _ h => h.2.symm)⟩

end FengWangKac
