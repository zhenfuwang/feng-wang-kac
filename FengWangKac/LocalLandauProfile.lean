import FengWangKac.MomentGrowthUpper
import FengWangKac.InitialControl

/-!
# Mass conservation and two-sided envelopes on bounded time intervals

Only the envelope on the current time interval enters the truncated
mass estimate. After mass conservation the global density bound controls
the diffusion coefficient and hence gives a Gaussian subsolution.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.IsClassicalLandauSolution

open WeakTimeMass MomentGrowth

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {K : ℝ}

private theorem continuous_truncated_local (h : IsClassicalLandauSolution f σ)
    (hu : LocalGaussianUpper f) :
    ContinuousOn (Function.uncurry (truncatedMass f)) (Ici 0 ×ˢ univ) := by
  intro z hz
  let T := z.1 + 1
  have ht : z.1 < T := lt_add_one _
  have hT : 0 ≤ T := hz.1.trans ht.le
  obtain ⟨A,_,α,hα,hg⟩ := hu T hT
  have hd : ContinuousOn (Function.uncurry (truncatedMass f)) (Icc 0 T ×ˢ univ) := by
    refine continuousOn_of_dominated
      (F := fun x : ℝ × ℝ => fun v => massCutoff x.2 v * f x.1 v)
      (fun x hx => ((MomentGrowth.cutoff_smooth x.2).continuous.mul
        (continuous_slice h hx.1.1)).aestronglyMeasurable)
      ?_ ((gaussian_integrable_velocity hα).const_mul A) ?_
    · intro x hx
      filter_upwards with v
      have hp : 0 ≤ massCutoff x.2 v := fluxCutoff_nonneg _ _
      have hn := h.nonneg _ hx.1.1 v
      rw [Real.norm_of_nonneg (mul_nonneg hp hn)]
      exact (mul_le_of_le_one_left hn (fluxCutoff_le_one _ _)).trans (hg _ hx.1 v)
    · filter_upwards with v
      have hx : Continuous (fun x : ℝ × ℝ => massCutoff x.2 v) :=
        (fluxCutoff_smooth 2).continuous.comp (continuous_snd.smul continuous_const)
      exact hx.continuousOn.mul (h.continuous.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx.1.1,mem_univ _⟩))
  refine (hd z ⟨⟨hz.1,ht.le⟩,hz.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.eventually (gt_mem_nhds ht))]
    with x hx hx'
  exact ⟨⟨hx.1,hx'.le⟩,hx.2⟩

theorem mass_of_upper_control (h : IsClassicalLandauSolution f σ) (hi : InitialControl a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hu : LocalGaussianUpper f) (T : ℝ) (hT : 0 ≤ T) :
    (∫ v, f T v) = 1 := by
  rcases hT.eq_or_lt with rfl | hT
  · exact hi.mass
  obtain ⟨A,hA,α,hα,hg⟩ := hu T hT.le
  have hc := continuous_truncated_local h hu
  obtain ⟨C,_,hb⟩ := action_bound (fluxCutoff_smooth 2) baseCutoff_compact
    (show 0 ≤ A * exp (α / 3) / (α / 3) by positivity)
    (show 0 < 2 * (α / 3) by positivity)
  let G := fun v : Velocity => A * exp (-α * ‖v‖ ^ 2)
  have hint : Integrable G := (gaussian_integrable_velocity hα).const_mul A
  have hl : truncatedMass f T 0 = truncatedMass f 0 0 := by
    refine WeakTimeMass.limit hc hT.le (C := C) (K := ∫ v, G v) (fun r hr hr' => ?_)
    refine scalar_change hT (time_section hc T r) ?_
    intro s hs'
    have hg' := hg s ⟨hs'.1.le,hs'.2.le⟩
    have hw := weight_of_upper (continuous_slice h hs'.1.le) (h.nonneg s hs'.1.le) hA hα hg'
    refine ⟨_,compact_test h hs hs'.1 hw (MomentGrowth.cutoff_smooth r) (massCutoff_compact hr),?_⟩
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hint.const_mul _)
    filter_upwards with v
    rw [norm_mul,Real.norm_of_nonneg (h.nonneg s hs'.1.le v),mul_comm (f s v)]
    exact mul_le_mul (hb _ hw v _ (h.factor s hs'.1 v) r hr hr') (hg' v)
      (h.nonneg s hs'.1.le v) (by positivity)
  simpa only [truncatedMass,massCutoff_zero,one_mul,hi.mass] using hl

theorem mass_of_local_upper (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hu : LocalGaussianUpper f) (T : ℝ) (hT : 0 ≤ T) :
    (∫ v, f T v) = 1 :=
  mass_of_upper_control h hi.control hs hu T hT

theorem local_profiles (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hK : 0 < K) (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K)
    (hm : ∀ t, 0 ≤ t → (∫ v, f t v) = 1) (hu : LocalGaussianUpper f) :
    (∀ t, 0 ≤ t → ∀ v, 0 < f t v) ∧
    ∀ T, 0 ≤ T → ∃ l > (0:ℝ), ∃ L > (0:ℝ), K ≤ L ∧
      ∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (f t) := by
  let C := MomentCoefficient.upper K
  have hC : 0 < C := MomentCoefficient.upper_pos hK.le
  have hc (t) (ht : 0 < t) (v p : Velocity) :
      landauQuadratic (f t) v p ≤ C * ‖p‖ ^ 2 :=
    (MomentCoefficient.estimates hK.le (h.nonneg t ht.le) (hm t ht.le) (hb t ht.le) v p).1
  have hp := h.positive_of_bounded_coefficients hi hC hc
  refine ⟨hp, ?_⟩
  intro T hT
  obtain ⟨A,hA,α,hα,hg⟩ := hu T hT
  let d := exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁)
  let b := 2 * a.L₁
  let κ := 2 * b * (3 * C) + 1
  have hd : 0 < d := exp_pos _
  have hκ : 0 ≤ κ := by
    have := a.gradient_pos
    unfold κ b
    positivity
  let l := min α (d * exp (-(κ*T)))
  let L := max K (max A b)
  have hL : K ≤ L := le_max_left _ _
  have hLA : A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLb : b ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hl : 0 < l := lt_min hα (by positivity)
  refine ⟨l,hl,L,hK.trans_le hL,hL,?_⟩
  intro t ht htT
  refine ⟨⟨hp t ht,hm t ht⟩,ae_of_all _ (fun v => ?_),ae_of_all _ (fun v => ?_)⟩
  · have hh : gaussianBarrier d b κ t v ≤ f t v :=
      h.finite_lower_of_bounded_coefficients hi hC hc t ht v
    refine le_trans ?_ hh
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le).trans ?_
    rw [gaussianBarrier, mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd.le
    linarith only [mul_le_mul_of_nonneg_right hLb (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_left htT hκ]
  · exact (hg t ⟨ht,htT⟩ v).trans (mul_le_mul hLA
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)))
      (exp_pos _).le (hK.trans_le hL).le)

end FengWangKac.IsClassicalLandauSolution
