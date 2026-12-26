import FengWangKac.MomentGrowthTest

/-!
# Linear growth on a finite time interval

The mean value theorem applies on each compactly supported test.
Letting the cutoff scale decrease to zero removes all constants that
depend on the time horizon or on the local regularity of the solution.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.MomentGrowth

variable {g : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {K A α T : ℝ}

def truncated (n : ℕ) (g : ℝ → Velocity → ℝ) (t r : ℝ) :=
  ∫ v, approx n r v * g t v

theorem truncated_zero (n : ℕ) (g : ℝ → Velocity → ℝ) (t : ℝ) :
    truncated n g t 0 = ∫ v, bracket v ^ (n+4) * g t v := by
  simp only [truncated,approx,massCutoff_zero,mul_one,power]

theorem continuous_slice (h : IsClassicalLandauSolution g σ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (g t) :=
  continuousOn_univ.mp (h.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨ht,mem_univ _⟩))

theorem truncated_continuous (n : ℕ) (h : IsClassicalLandauSolution g σ)
    (hα : 0 < α) (hu : ∀ t ∈ Icc 0 T, ∀ v, g t v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    ContinuousOn (Function.uncurry (truncated n g)) (Icc 0 T ×ˢ univ) := by
  refine continuousOn_of_dominated
    (F := fun z : ℝ × ℝ => fun v => approx n z.2 v * g z.1 v)
    (fun z hz => ((approx_smooth n z.2).continuous.mul
      (continuous_slice h hz.1.1)).aestronglyMeasurable) ?_ (gaussian_power (n+4) A hα) ?_
  · intro z hz
    filter_upwards with v
    have hx : 0 ≤ massCutoff z.2 v := fluxCutoff_nonneg _ _
    have hp := h.nonneg z.1 hz.1.1 v
    have hv := bracket_pos v
    rw [approx,power,Real.norm_of_nonneg (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hp (fluxCutoff_le_one _ _)).trans
      (hu z.1 hz.1 v)) (pow_pos hv _).le
  · filter_upwards with v
    have hx : Continuous (fun z : ℝ × ℝ => approx n z.2 v) :=
      continuous_const.mul ((fluxCutoff_smooth 2).continuous.comp (continuous_snd.smul continuous_const))
    exact hx.continuousOn.mul (h.continuous.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun _ hz => ⟨hz.1.1,mem_univ _⟩))

theorem truncated_linear_bound {M : ℝ → ℝ → ℝ} {C B : ℝ}
    (hc : ContinuousOn (Function.uncurry M) (Icc 0 T ×ˢ univ))
    (hT : 0 < T) (hd : ∀ r, 0 < r → r ≤ 1 → ∀ t ∈ Ioo 0 T,
      ∃ d, HasDerivAt (fun s => M s r) d t ∧ d ≤ C + B * r) :
    M T 0 ≤ M 0 0 + C * T := by
  have hlim (s : ℝ) (hs : s ∈ Icc 0 T) : Tendsto (M s) (𝓝[>] 0) (𝓝 (M s 0)) :=
    (continuousOn_univ.mp (hc.comp (show Continuous (fun r : ℝ => (s,r)) from
      continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hs,mem_univ _⟩)) : Continuous (M s)).continuousWithinAt
  have hl : Tendsto (fun r => (C + B * r) * T) (𝓝[>] 0) (𝓝 (C * T)) := by
    have h' : Continuous (fun r : ℝ => (C + B * r) * T) := by fun_prop
    simpa using (h'.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine le_of_tendsto_of_tendsto (hlim T ⟨hT.le,le_rfl⟩)
    ((hlim 0 ⟨le_rfl,hT.le⟩).add hl) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with r hr hr'
  let m := fun s => M s r
  have h₁ : ContinuousOn m (Icc 0 T) :=
    hc.comp (show Continuous (fun t : ℝ => (t,r)) from continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨h,mem_univ _⟩)
  have h₂ : DifferentiableOn ℝ m (Ioo 0 T) :=
    fun s hs => (hd r hr hr'.le s hs).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope m hT h₁ h₂
  obtain ⟨d,hd',hle⟩ := hd r hr hr'.le s hs
  change HasDerivAt m d s at hd'
  rw [← hd'.deriv,he,sub_zero,div_le_iff₀ hT] at hle
  change m T ≤ m 0 + (C + B * r) * T
  linarith only [hle]

theorem interval (n : ℕ) (h : IsClassicalLandauSolution g σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ))
    (hK : 0 < K) (hA : 0 < A) (hα : 0 < α) (hT : 0 ≤ T)
    (hm : ∀ t ∈ Ioo 0 T, (∫ v, g t v) = 1)
    (he : ∀ t ∈ Ioo 0 T, (∫ v, ‖v‖ ^ 2 * g t v) = 3)
    (hb : ∀ t ∈ Ioo 0 T, ∀ v, g t v ≤ K)
    (hu : ∀ t ∈ Icc 0 T, ∀ v, g t v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    (∫ v, bracket v ^ (n+4) * g T v) ≤
      (∫ v, bracket v ^ (n+4) * g 0 v) + slope n K * T := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  obtain ⟨M,hM,happrox⟩ := approximation n hK.le
    (by positivity : 0 ≤ A * exp (α/3) / (α/3)) (by positivity : 0 < 2 * (α/3))
  let G := ∫ v : Velocity, bracket v ^ (n+4) * (A * exp (-α * ‖v‖ ^ 2))
  rw [← truncated_zero,← truncated_zero]
  refine truncated_linear_bound (B := M * G) (truncated_continuous n h hα hu) hT ?_
  intro r hr hr' t ht
  have hu' := hu t ⟨ht.1.le,ht.2.le⟩
  have hc := (h.space t ht.1).continuous
  have hn := h.nonneg t ht.1.le
  have hw := weight_of_upper hc hn hA hα hu'
  have hf : Data n K (g t) :=
    ⟨hc,hn,hb t ht,hm t ht,he t ht,integrable_of_upper _ hc hn hα hu'⟩
  refine ⟨_,compact_test h hs ht.1 hw (approx_smooth n r) (approx_compact n hr),?_⟩
  rw [mul_right_comm M G r]
  exact approx_integral_bound hf hα hu' hr hM (σ t) (h.factor t ht.1)
    (happrox _ hf hw (σ t) (h.factor t ht.1) r hr hr')

end FengWangKac.MomentGrowth
