import FengWangKac.KacTestRegularity
import FengWangKac.ScoreReference

/-!
# Distributional particle flux away from collisions

On a compact set of distinct configurations the Coulomb action is
bounded. Thus the density times the weak score yields a locally
integrable pair flux. Integration by parts moves one derivative of the
generator from a smooth test to this flux.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F φ : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {L : Set (Configuration N)} {i j : Fin N}

/-- The physical pair flux, extended by zero outside the chosen set. -/
def localPairFlux (L : Set (Configuration N)) (F : Configuration N → ℝ)
    (A : Configuration N → Configuration N) (i j : Fin N) : Configuration N → Velocity :=
  L.indicator fun W => F W • coulomb (W i - W j) (A W i - A W j)

namespace KacMollifiedFlux

private theorem measurable_inner {X B : Configuration N → Velocity}
    (hx : Continuous X) (hi : Integrable B) :
    AEStronglyMeasurable (fun W => ⟪X W, B W⟫_ℝ) volume :=
  (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
    Continuous (fun z : Velocity × Velocity => ⟪z.1, z.2⟫_ℝ)).comp_aestronglyMeasurable
    (hx.aestronglyMeasurable.prodMk hi.aestronglyMeasurable)

theorem integrable_pairing {X B : Configuration N → Velocity}
    (hx : Continuous X) (hk : HasCompactSupport X) (hi : Integrable B) :
    Integrable (fun W => ⟪X W, B W⟫_ℝ) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hx
  refine (hi.norm.const_mul C).mono' (measurable_inner hx hi) ?_
  filter_upwards with W
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC W) (norm_nonneg _))

theorem integrable_action {B : Configuration N → Velocity}
    (hi : Integrable B) (hL : IsCompact L) (hs : ∀ W ∈ L, Function.Injective W)
    (hij : i ≠ j) :
    Integrable (L.indicator fun W => coulomb (W i - W j) (B W)) := by
  let Z := fun W : Configuration N => W i - W j
  have hz : Continuous Z := (continuous_apply i).sub (continuous_apply j)
  have hc : ContinuousOn (fun W => ‖Z W‖⁻¹) L :=
    hz.norm.continuousOn.inv₀ fun W hW =>
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hs W hW).ne hij))
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable (fun W => coulomb (Z W) (B W)) volume := by
    have hr := ((measurable_inner hz hi).aemeasurable.div
      (hz.norm.pow 2).aemeasurable).aestronglyMeasurable
    exact hz.norm.measurable.inv.aestronglyMeasurable.smul
      (hi.aestronglyMeasurable.sub (hr.smul hz.aestronglyMeasurable))
  refine (hi.norm.mul_const |C|).mono' (hm.indicator hL.measurableSet) ?_
  filter_upwards with W
  by_cases hW : W ∈ L
  · rw [Set.indicator_of_mem hW]
    refine (norm_coulomb_le (Z W) (B W)).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((hC W hW).trans (le_abs_self _))) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hW, norm_zero]
    exact mul_nonneg (norm_nonneg _) (abs_nonneg _)

end KacMollifiedFlux

theorem HasWeakScore.integrable_localPairFlux (ha : HasWeakScore F A) (hL : IsCompact L)
    (hs : ∀ W ∈ L, Function.Injective W) (hij : i ≠ j) :
    Integrable (localPairFlux L F A i j) := by
  have hi : Integrable (fun W => F W • (A W i - A W j)) := by
    simp_rw [smul_sub]
    exact (ha.integrable i).sub' (ha.integrable j)
  have he (z p : Velocity) (a : ℝ) : coulomb z (a • p) = a • coulomb z p := by
    simp only [coulomb, real_inner_smul_right, div_eq_mul_inv]
    module
  simpa only [localPairFlux, he] using KacMollifiedFlux.integrable_action hi hL hs hij

namespace KacMollifiedFlux

private theorem integrable_score_pairing (ha : HasWeakScore F A)
    {X : Configuration N → Velocity} (hx : Continuous X) (hk : HasCompactSupport X)
    (i : Fin N) : Integrable (fun W => ⟪A W i, X W⟫_ℝ * F W) := by
  refine (integrable_pairing hx hk (ha.integrable i)).congr ?_
  filter_upwards with W
  rw [real_inner_smul_right, real_inner_comm, mul_comm]

private theorem pair_regular (hi : Integrable F) (hL : IsCompact L)
    (hs : ∀ W ∈ L, Function.Injective W) (hφ : ContDiff ℝ ∞ φ)
    (hk : tsupport φ ⊆ L) (hij : i ≠ j) (k : Fin N) :
    Integrable (fun W => particleDivergence (kacPairFlux φ i j) k W * F W) := by
  have hc := contDiff_kacPairFlux hφ (fun W hw => hs W (hk hw)) hij
  have ht : HasCompactSupport (kacPairFlux φ i j) :=
    hL.of_isClosed_subset (isClosed_tsupport _) ((tsupport_kacPairFlux_subset _ _ _).trans hk)
  have hd := (contDiff_particleDivergence hc k).continuous
  exact hi.bdd_mul hd.aestronglyMeasurable
    ((compact_particleDivergence hc ht k).exists_bound_of_continuous hd)

theorem pair_ibp (ha : HasWeakScore F A) (hi : Integrable F) (hL : IsCompact L)
    (hs : ∀ W ∈ L, Function.Injective W) (hφ : ContDiff ℝ ∞ φ)
    (hk : tsupport φ ⊆ L) (hij : i ≠ j) :
    Integrable (fun W => (particleDivergence (kacPairFlux φ i j) i W -
      particleDivergence (kacPairFlux φ i j) j W) * F W) ∧
    (∫ W, (particleDivergence (kacPairFlux φ i j) i W -
      particleDivergence (kacPairFlux φ i j) j W) * F W) =
      -(∫ W, ⟪particleGradient φ i W, localPairFlux L F A i j W⟫_ℝ) -
      -(∫ W, ⟪particleGradient φ j W, localPairFlux L F A i j W⟫_ℝ) := by
  have hd := pair_regular hi hL hs hφ hk hij
  have hc := contDiff_kacPairFlux hφ (fun W hw => hs W (hk hw)) hij
  have ht : HasCompactSupport (kacPairFlux φ i j) :=
    hL.of_isClosed_subset (isClosed_tsupport _) ((tsupport_kacPairFlux_subset _ _ _).trans hk)
  have hφk : HasCompactSupport φ := hL.of_isClosed_subset (isClosed_tsupport _) hk
  have ha' := integrable_score_pairing ha hc.continuous ht
  have hb (k : Fin N) := integrable_pairing (contDiff_particleGradient hφ k).continuous
    (compact_particleGradient (hφ.differentiable (by simp)) hφk k)
    (ha.integrable_localPairFlux hL hs hij)
  simp_rw [sub_mul]
  refine ⟨(hd i).sub' (hd j), ?_⟩
  have hn (x y : ℝ) : -x - -y = -(x - y) := by ring
  rw [integral_sub (hd i) (hd j), ha.weak i _ (hc.of_le (by simp)) ht,
    ha.weak j _ (hc.of_le (by simp)) ht, hn, hn, neg_inj, ← integral_sub (ha' i) (ha' j),
    ← integral_sub (hb i) (hb j)]
  apply integral_congr_ae
  filter_upwards with W
  by_cases hW : W ∈ L
  · rw [← sub_mul, ← inner_sub_left, ← inner_sub_left, localPairFlux,
      Set.indicator_of_mem hW, real_inner_smul_right, kacPairFlux, coulomb_symmetric,
      real_inner_comm, mul_comm]
  · have h : W ∉ tsupport φ := fun h => hW (hk h)
    simp [kacPairFlux, particleGradient_zero_outside h, coulomb]

end KacMollifiedFlux
end FengWangKac
