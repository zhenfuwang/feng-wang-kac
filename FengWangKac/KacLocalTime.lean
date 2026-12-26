import FengWangKac.KacBumpBounds
import FengWangKac.KacLocalPrimitive
import FengWangKac.KacLocalCost

/-!
# Time integration of the mollified local entropy

For a fixed small smoothing radius, the density, its logarithm and its
time derivative are bounded on the support of the test. This yields the
chain rule for the spatial integral without requiring time regularity of
the unmollified score.
-/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {K L : Set (Configuration N)} {n : ℕ}
  {χ : Configuration N → ℝ} {F : ℝ → Configuration N → ℝ}

theorem localEntropy_eq_on (hs : Function.support χ ⊆ K) (f : Configuration N → ℝ) :
    localEntropy χ f = ∫ V in K, χ V * (f V * log (f V)) := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro V hv
  rw [show χ V = 0 from by_contra fun h => hv (hs h),zero_mul]

theorem IsWeakKacSolution.localEntropy_mollified (hF : IsWeakKacSolution F)
    (hχ : Continuous χ) (hk : Function.support χ ⊆ K)
    (hK : IsCompact K) (hL : IsCompact L) (hd : ∀ W ∈ L, Function.Injective W)
    (hs : ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L)
    {a C : ℝ} (ha : 0 < a)
    (hf : ∀ s, 0 ≤ s → ∀ V ∈ K, particleMollify n (F s) V ∈ Icc a C)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    IntervalIntegrable (fun s => ∫ V, localEntropyTest χ n (F s) V *
      particleMollifiedRate n (F s) V) volume r t ∧
    (∫ s in r..t, ∫ V, localEntropyTest χ n (F s) V * particleMollifiedRate n (F s) V) =
      localEntropy χ (particleMollify n (F t)) - localEntropy χ (particleMollify n (F r)) := by
  obtain ⟨B,hB,hb⟩ := KacBump.rate_on_compact hK hL hd hs
  let P := fun s => particleMollify n (F s)
  let D := fun s => particleMollifiedRate n (F s)
  let X := fun s V => χ V * (P s V * log (P s V))
  let Y := fun s V => localEntropyTest χ n (F s) V * D s V
  have hq : (fun s => ∫ V, localEntropyTest χ n (F s) V * particleMollifiedRate n (F s) V) =
      fun s => ∫ V in K, Y s V := by
    funext s
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro V hv
    simp [Y,localEntropyTest, show χ V = 0 from by_contra fun h => hv (hk h)]
  rw [hq,localEntropy_eq_on hk,localEntropy_eq_on hk]
  have hi (s) (hs' : s ∈ Icc r t) := hr.trans hs'.1
  have hx (s) (hs' : s ∈ Icc r t) : Continuous (P s) :=
    (particleMollify_smooth (hF.integrable (hi _ hs')).locallyIntegrable n).continuous
  have hp (s) (hs' : s ∈ Icc r t) (V) (hv : V ∈ K) : P s V ≠ 0 :=
    (ha.trans_le (hf s (hi _ hs') V hv).1).ne'
  have hy (s) (hs' : s ∈ Icc r t) : ContinuousOn (D s) K ∧ ∀ V ∈ K, ‖D s V‖ ≤ B :=
    hb _ (hF.integrable (hi _ hs')) (hF.nonneg s (hi _ hs')) (hF.mass s (hi _ hs'))
  have ht := hr.trans hrt
  have hsub : Icc r t ⊆ Icc 0 t := Icc_subset_Icc_left hr
  have hxt (V) : ContinuousOn (fun s => P s V) (Icc r t) :=
    (hF.continuous_particleMollify_time n V ht).mono hsub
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
      ((hF.continuous_particleMollifiedRate_time (hsep V hv) ht).mono hsub)
  · intro V hv s h
    have hder := hF.hasDerivAt_particleMollify_time (hsep V hv) (hr.trans_lt h.1)
    have hm := (Real.hasDerivAt_mul_log (hp s (Ioo_subset_Icc_self h) V hv)).comp s hder
    simpa only [X,Y,localEntropyTest,P,D,Function.comp_def,mul_assoc] using hm.const_mul (χ V)
  · intro s h V hv
    unfold X
    rw [norm_mul]
    exact mul_le_mul ((hR V hv).trans (le_abs_self _))
      ((hM _ (hf s (hi _ h) V hv)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  · intro s h V hv
    unfold Y localEntropyTest
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul ((hR V hv).trans (le_abs_self _))
      ((hQ _ (hf s (hi _ h) V hv)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
      ((hy s h).2 V hv) (norm_nonneg _) (by positivity)

end FengWangKac
