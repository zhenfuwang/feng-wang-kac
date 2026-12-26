import FengWangKac.KacRound
import FengWangKac.KacAngularDivergence
import FengWangKac.KacAngularTranslate
import FengWangKac.PairRadial

/-!
# The inverse cube of the pair distance

Away from coincidences the collision weight is smooth. Pair rotations
preserve it. A bound on its derivative on a compact set controls its
increment along every segment contained in that set.
-/

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ}

/-- The commutator between angular differentiation of radial convolution
and multiplication by the inverse cube of the relative speed. -/
def angularError (L : Set (Configuration N)) (F : Configuration N → ℝ)
    (i j : Fin N) (k : Fin 3) (n : ℕ) (V : Configuration N) :=
  angular (roundMollify n (L.indicator fun W => ‖W i - W j‖⁻¹ ^ 3 * F W)) i j k V -
    ‖V i - V j‖⁻¹ ^ 3 * angular (roundMollify n F) i j k V

namespace KacRoundError

open KacAngular

variable {L : Set (Configuration N)} {V W : Configuration N} {i j : Fin N}
  {F : Configuration N → ℝ}

def coeff (i j : Fin N) (W : Configuration N) := ‖W i - W j‖⁻¹ ^ 3

theorem smooth (h : V i ≠ V j) : ContDiffAt ℝ ∞ (coeff i j) V := by
  have hz : ContDiffAt ℝ ∞ (fun W : Configuration N => W i - W j) V :=
    ((contDiff_apply ℝ Velocity i).sub (contDiff_apply ℝ Velocity j)).contDiffAt
  have hne := sub_ne_zero.mpr h
  exact ((hz.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).pow 3

theorem invariant (h : V i ≠ V j) (k : Fin 3) : angular (coeff i j) i j k V = 0 := by
  have hij : i ≠ j := fun h' => h (congrArg V h')
  have hr : coeff i j = regularWeight 0 ∘ separationSq i j := by
    funext W
    rw [Function.comp_apply,regularWeight_zero,coeff,inv_pow]
  have hs : separationSq j i = separationSq i j := funext fun W => by
    simp only [separationSq,norm_sub_rev (W i) (W j)]
  have hp : 0 < separationSq i j V + 0 := by
    rw [add_zero]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
  have he := particleGradient_separation hij.symm (regularWeight_diff
    (by rw [hs]; exact hp : 0 < separationSq j i V + 0))
  rw [hs] at he
  rw [angular_eq_inner,hr,particleGradient_separation hij (regularWeight_diff hp),he,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left,← neg_sub (V i) (V j),
    inner_neg_left,field_orthogonal]
  ring

theorem integrable_indicator (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hij : i ≠ j) (hi : Integrable F) :
    Integrable (L.indicator fun W => coeff i j W * F W) := by
  have hc : ContinuousOn (coeff i j) L :=
    fun W hw => (smooth ((hs W hw).ne hij)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn hc
  have ha : Measurable (L.indicator (coeff i j)) := by
    apply Measurable.indicator _ hL.measurableSet
    unfold coeff
    fun_prop
  rw [show L.indicator (fun W => coeff i j W * F W) = fun W => L.indicator (coeff i j) W * F W from
    funext fun _ => Set.indicator_mul_left _ _ _]
  apply hi.bdd_mul ha.aestronglyMeasurable
  refine ⟨|B|,fun W => ?_⟩
  by_cases hw : W ∈ L
  · rw [indicator_of_mem hw]
    exact (hB W hw).trans (le_abs_self B)
  · rw [indicator_of_notMem hw,norm_zero]
    exact abs_nonneg _

theorem uniform_increment (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hij : i ≠ j) :
    ∃ M > (0 : ℝ), ∀ (V : Configuration N) (r : ℝ),
      (∀ W, ‖V-W‖ ≤ r → W ∈ L) → ∀ W, ‖V-W‖ ≤ r →
        |coeff i j W - coeff i j V| ≤ M * ‖V-W‖ := by
  have hc : ContinuousOn (fderiv ℝ (coeff i j)) L :=
    fun W hw => ((smooth ((hs W hw).ne hij)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn hc
  refine ⟨|B| + 1,by positivity,fun X r hb Y hy => ?_⟩
  have hr : 0 ≤ r := (norm_nonneg _).trans hy
  have hsub : closedBall X r ⊆ L := by
    intro Z hz
    exact hb Z (by rwa [mem_closedBall,dist_comm,dist_eq_norm] at hz)
  have hd (Z) (hz : Z ∈ closedBall X r) :=
    (smooth ((hs Z (hsub hz)).ne hij)).differentiableAt (by simp)
  have he := (convex_closedBall X r).norm_image_sub_le_of_norm_fderiv_le hd
    (fun Z hz => hB Z (hsub hz)) (mem_closedBall_self hr)
    (show Y ∈ closedBall X r by rwa [mem_closedBall,dist_comm,dist_eq_norm])
  rw [norm_sub_rev X]
  exact he.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))

end KacRoundError
end FengWangKac
