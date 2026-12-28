import FengWangKac.SharpPowerInitial

/-! # Continuity of a fixed spatial convolution up to the initial time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → Velocity → E} {k : Velocity → ℝ}

theorem kernel_trace (hw : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hk : Continuous k) (hc : HasCompactSupport k) (h : ℝ) (v : Velocity) :
    ContinuousOn (fun t => ∫ y, k y • w t (v - h • y)) (Icc (0:ℝ) 1) := by
  have he : ContinuousOn (fun z : ℝ × Velocity => w z.1 (v - h • z.2))
      (Icc (0:ℝ) 1 ×ˢ tsupport k) :=
    hw.comp (continuous_fst.prodMk
      (continuous_const.sub (continuous_const.smul continuous_snd))).continuousOn
      fun _ hz => ⟨hz.1.1,mem_univ _⟩
  obtain ⟨M,hm⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn he
  refine continuousOn_of_dominated (F := fun t y => k y • w t (v - h • y))
    ?_ ?_ ((hk.integrable_of_hasCompactSupport hc).norm.mul_const M) ?_
  · intro t ht
    have ht' : Continuous (fun y => w t (v - h • y)) :=
      hw.comp_continuous (continuous_const.prodMk
        (continuous_const.sub (continuous_const.smul continuous_id)))
        fun _ => ⟨ht.1,mem_univ _⟩
    exact (hk.smul ht').aestronglyMeasurable
  · intro t ht
    filter_upwards with y
    by_cases hy : k y = 0
    · simp [hy]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hm (t,y) ⟨ht,subset_tsupport k hy⟩) (norm_nonneg _)
  filter_upwards with y
  exact continuousOn_const.smul (hw.comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ ht => ⟨ht.1,mem_univ _⟩)

theorem kernel_derivative_trace (hw : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hh : 0 < h) (v x : Velocity) :
    ContinuousOn (fun t => fderiv ℝ (smooth h (w t)) v x) (Icc (0:ℝ) 1) := by
  refine (kernel_trace hw
    ((kernel_smooth.continuous_fderiv (by simp)).clm_apply (continuous_const (y := h⁻¹ • x)))
    (kernel_compact.fderiv_apply ℝ _) h v).congr ?_
  intro t ht
  exact kernel_derivative (hw.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ => ⟨ht.1,mem_univ _⟩) hh v x

end FengWangKac.Sharp
