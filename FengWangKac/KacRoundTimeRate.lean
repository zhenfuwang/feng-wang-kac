import FengWangKac.KacAngularGenerator
import FengWangKac.KacRoundErrorKernel
import FengWangKac.KacBumpBounds

/-!
# Time differentiation of a radial convolution

A translated round kernel gives a compact smooth test. If its support
avoids the diagonals, the weak equation differentiates its expectation
at every positive time. The angular representation of the generator gives
joint continuity on compact sets of observation and source velocities.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace FengWangKac

open KacRoundError

variable {N n : ℕ} {K L : Set (Configuration N)}

/-- The spatial convolution of the weak generator, tested at the observation V. -/
def roundMollifiedRate (n : ℕ) (F : Configuration N → ℝ) (V : Configuration N) :=
  ∫ W, kacGenerator (shifted n V) W * F W

/-- The normalized negative rate of local entropy for the round mollifier. -/
def roundEntropyRate (χ : Configuration N → ℝ) (n : ℕ) (F : Configuration N → ℝ) : ℝ :=
  -(∫ V, χ V * (Real.log (roundMollify n F V) + 1) * roundMollifiedRate n F V) / N

namespace IsWeakKacSolution

variable {F : ℝ → Configuration N → ℝ}

theorem continuous_roundMollify_time (hF : IsWeakKacSolution F) (n : ℕ) (V : Configuration N)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t => roundMollify n (F t) V) (Icc 0 T) :=
  hF.continuous_compact_test (shift_smooth n V) (shift_compact n V) hT

theorem continuous_roundMollifiedRate_time (hF : IsWeakKacSolution F)
    {n : ℕ} {V : Configuration N}
    (hs : ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → Function.Injective W)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t => roundMollifiedRate n (F t) V) (Icc 0 T) :=
  hF.continuous_compact_test
    (contDiff_kacGenerator (shift_smooth n V)
      (fun W hW => hs W (shift_support hW)))
    (compact_kacGenerator (shift_compact n V)) hT

theorem hasDerivAt_roundMollify_time (hF : IsWeakKacSolution F)
    {n : ℕ} {V : Configuration N}
    (hs : ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → Function.Injective W)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => roundMollify n (F s) V) (roundMollifiedRate n (F t) V) t :=
  hF.hasDerivAt_compact_test (shift_smooth n V) (shift_compact n V)
    (fun W hW => hs W (shift_support hW)) ht

end IsWeakKacSolution

namespace KacRound

open KacAngular

/-- Differentiate the second variable along a pair rotation, leaving
the observation variable fixed. -/
private theorem angular_joint {f : Configuration N → Configuration N → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (i j : Fin N) (k : Fin 3) :
    ContDiff ℝ ∞ (fun z : Configuration N × Configuration N => angular (f z.1) i j k z.2) := by
  have he (z : Configuration N × Configuration N) :
      angular (f z.1) i j k z.2 = fderiv ℝ (Function.uncurry f) z (0, direction i j k z.2) := by
    have hI : HasFDerivAt (fun W : Configuration N => (z.1,W))
        (ContinuousLinearMap.inr ℝ (Configuration N) (Configuration N)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hd := ((hf.differentiable (by simp)) z).hasFDerivAt.comp z.2 hI
    exact (angular_eq_fderiv hd.differentiableAt i j k).trans
      (congrArg (fun A : Configuration N →L[ℝ] ℝ => A (direction i j k z.2)) hd.fderiv)
  simp_rw [he]
  exact (hf.fderiv_right (by simp)).clm_apply
    (contDiff_const.prodMk ((direction i j k).contDiff.comp contDiff_snd))

private theorem generator_joint (n : ℕ) (hd : ∀ W ∈ L, Function.Injective W) :
    ContinuousOn (fun z : Configuration N × Configuration N =>
      kacGenerator (shifted n z.1) z.2) (K ×ˢ L) := by
  let g (i j : Fin N) (z : Configuration N × Configuration N) :=
    ‖z.2 i - z.2 j‖⁻¹ ^ 3 * ∑ k, angular (angular (shifted n z.1) i j k) i j k z.2
  have hb : ContDiff ℝ ∞ (Function.uncurry (shifted (N := N) n)) :=
    (roundBump_smooth n).comp (contDiff_fst.sub contDiff_snd)
  refine ContinuousOn.congr (f := fun z => (∑ i, ∑ j ∈ Finset.Ioi i, g i j z) / N)
    ?_ fun z hz => kacGenerator_eq_angular (shift_smooth n z.1) (hd z.2 hz.2)
  apply ContinuousOn.div_const
  refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j hj => ?_
  have hs : Continuous (fun z : Configuration N × Configuration N => ‖z.2 i - z.2 j‖) :=
    (((continuous_apply i).comp continuous_snd).sub
      ((continuous_apply j).comp continuous_snd)).norm
  have hne : ∀ z ∈ K ×ˢ L, ‖z.2 i - z.2 j‖ ≠ 0 :=
    fun z hz => norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hd z.2 hz.2).ne (Finset.mem_Ioi.mp hj).ne))
  refine ((hs.continuousOn.inv₀ hne).pow 3).mul (continuousOn_finset_sum _ fun k _ => ?_)
  exact (angular_joint (f := fun V => angular (shifted n V) i j k)
    (angular_joint hb i j k) i j k).continuous.continuousOn

/-- For a fixed small radius the constants depend on the two compact sets
and the radius, uniformly for every probability density. -/
theorem rate_on_compact (hK : IsCompact K) (hL : IsCompact L)
    (hd : ∀ W ∈ L, Function.Injective W)
    (hs : ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    ∃ B > (0 : ℝ), ∀ F : Configuration N → ℝ, Integrable F → (∀ᵐ W ∂volume, 0 ≤ F W) →
      (∫ W, F W) = 1 → ContinuousOn (roundMollifiedRate n F) K ∧
        ∀ V ∈ K, ‖roundMollifiedRate n F V‖ ≤ B := by
  let G := fun V W : Configuration N => kacGenerator (shifted n V) W
  have hc : ContinuousOn (Function.uncurry G) (K ×ˢ L) := generator_joint n hd
  obtain ⟨M,hM⟩ := (hK.prod hL).exists_bound_of_continuousOn hc
  let B := |M| + 1
  have hB : 0 < B := by unfold B; positivity
  have hz (V) (hv : V ∈ K) (W) (hw : W ∉ L) : G V W = 0 :=
    kacGenerator_zero_outside fun h => hw (hs V hv W (shift_support h))
  have hg (V) (hv : V ∈ K) (W) : ‖G V W‖ ≤ B := by
    by_cases hw : W ∈ L
    · exact (hM (V,W) ⟨hv,hw⟩).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    · rw [hz V hv W hw,norm_zero]
      exact hB.le
  refine ⟨B,hB,?_⟩
  intro F hi hp hm
  have ha (V) (hv : V ∈ K) : AEStronglyMeasurable (fun W => G V W * F W) volume :=
    (contDiff_kacGenerator (shift_smooth n V) (fun W hw =>
      hd W (hs V hv W (shift_support hw)))).continuous.aestronglyMeasurable.mul
        hi.aestronglyMeasurable
  have hb (V) (hv : V ∈ K) : ∀ᵐ W ∂volume, ‖G V W * F W‖ ≤ B * F W := by
    filter_upwards [hp] with W hw
    rw [norm_mul,Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (hg V hv W) hw
  constructor
  · refine continuousOn_of_dominated ha hb (hi.const_mul B) (ae_of_all _ ?_)
    intro W
    by_cases hw : W ∈ L
    · exact (hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hv => ⟨hv,hw⟩)).mul continuousOn_const
    · apply (continuousOn_const (c := (0 : ℝ))).congr
      intro V hv
      exact (congrArg (· * F W) (hz V hv W hw)).trans (zero_mul _)
  · intro V hv
    refine (norm_integral_le_of_norm_le (hi.const_mul B) (hb V hv)).trans_eq ?_
    rw [integral_const_mul,hm,mul_one]

end KacRound
end FengWangKac
