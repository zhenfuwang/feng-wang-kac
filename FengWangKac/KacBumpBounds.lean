import FengWangKac.KacBumpJoint
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact bounds for regularized production

Any compact set away from the diagonals admits a compact neighborhood
with the same property. For each sufficiently narrow mollifier the rate
of change of the density is bounded on the original set, uniformly in
time. The bound here may depend on the smoothing scale.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {K L : Set (Configuration N)} {n : ℕ}

theorem particle_distinct_open (N : ℕ) :
    IsOpen {V : Configuration N | Function.Injective V} := by
  have he : {V : Configuration N | Function.Injective V} =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : i ≠ j, {V : Configuration N | V i ≠ V j} := by
    ext V
    simp only [mem_setOf_eq,mem_iInter]
    exact ⟨fun h _ _ => h.ne, fun h _ _ he' => by_contra fun hij => h _ _ hij he'⟩
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

theorem exists_particle_buffer (hK : IsCompact K) (hd : ∀ V ∈ K, Function.Injective V) :
    ∃ L : Set (Configuration N), IsCompact L ∧ K ⊆ L ∧ (∀ W ∈ L, Function.Injective W) ∧
      ∀ᶠ n : ℕ in atTop, ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L := by
  obtain ⟨δ,hδ,hs⟩ := hK.exists_cthickening_subset_open (particle_distinct_open N)
    (fun V hv => hd V hv)
  refine ⟨cthickening δ K,hK.cthickening,self_subset_cthickening K,fun _ hw => hs hw,?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
    with n hn V hv W hw
  exact mem_cthickening_of_dist_le W V δ K hv (by
    rw [dist_comm,dist_eq_norm]
    exact hw.trans (le_of_lt hn))

namespace KacBump

theorem rate_on_compact (hK : IsCompact K) (hL : IsCompact L)
    (hd : ∀ W ∈ L, Function.Injective W)
    (hs : ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    ∃ B > (0 : ℝ), ∀ F : Configuration N → ℝ, Integrable F → (∀ᵐ W ∂volume, 0 ≤ F W) →
      (∫ W, F W) = 1 → ContinuousOn (particleMollifiedRate n F) K ∧
        ∀ V ∈ K, ‖particleMollifiedRate n F V‖ ≤ B := by
  let G := fun V W : Configuration N => kacGenerator (particleBumpTest n V) W
  have hc : ContinuousOn (Function.uncurry G) (K ×ˢ L) :=
    fun z hz => (generator_joint n (hd _ hz.2)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (hK.prod hL).exists_bound_of_continuousOn hc
  let B := |M| + 1
  have hB : 0 < B := by unfold B; positivity
  have hz (V) (hv : V ∈ K) (W) (hw : W ∉ L) : G V W = 0 :=
    kacGenerator_zero_outside fun h => hw (hs V hv W (particleBumpTest_tsupport h))
  have hg (V) (hv : V ∈ K) (W) : ‖G V W‖ ≤ B := by
    by_cases hw : W ∈ L
    · exact (hM (V,W) ⟨hv,hw⟩).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    · rw [hz V hv W hw,norm_zero]
      exact hB.le
  refine ⟨B,hB,?_⟩
  intro F hi hp hm
  have ha (V) (hv : V ∈ K) : AEStronglyMeasurable (fun W => G V W * F W) volume :=
    (contDiff_kacGenerator (particleBumpTest_smooth n V) (fun W hw =>
      hd W (hs V hv W (particleBumpTest_tsupport hw)))).continuous.aestronglyMeasurable.mul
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

end KacBump
end FengWangKac
