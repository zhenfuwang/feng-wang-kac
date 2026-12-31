import FengWangKac.BoltzmannHSUControl

/-! # Integrating one-sided tests in time without a Gaussian assumption on the competitor -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

variable {u' : ℝ → Velocity → ℝ}

theorem slice_finite (hu : SphereEvolution u E) (ht : 0 ≤ t) : Finite (u t) :=
  finite_base (hu.kinetic t ht) (hu.measurable.comp (measurable_const.prodMk measurable_id))

theorem q_time (hu : SphereEvolution u E) (T : ℝ) :
    Integrable (Function.uncurry fun t => Q sphereRate (u t) (u t))
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  have hm := measurable_Q sphereRate hu.measurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (slice_finite hu ht.1.le).q_int
  refine (integrable_const (4*√E)).mono'
    (hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (slice_finite hu ht.1.le).q_norm (hu.kinetic t ht.1.le)

theorem reading_time (hu : SphereEvolution u E) (hu' : SphereEvolution u' E)
    (hR : 0 ≤ R) (T : ℝ) :
    Integrable (Function.uncurry fun t => reading R (u t) (u' t))
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  have hm : Measurable (Function.uncurry fun t => detector R (u t) (u' t)) :=
    ((trim_meas R).comp measurable_snd).mul
      (active_meas.comp (hu.measurable.sub hu'.measurable))
  exact ((q_time hu T).sub (q_time hu' T)).bdd_mul hm.aestronglyMeasurable
    ⟨R,fun _ => detector_bound hR _ _ _⟩

theorem gap_time (hu : SphereEvolution u E) (hu' : SphereEvolution u' E) (T : ℝ) :
    IntegrableOn (fun s => gapCost (u s) (u' s)) (Ioc 0 T) := by
  have hm : Measurable (Function.uncurry fun t => heavy (gap (u t) (u' t))) :=
    (weight_meas.comp measurable_snd).mul ((hu.measurable.sub hu'.measurable).max measurable_const)
  refine (integrable_const (1+E)).mono'
    (hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hk := hu.kinetic t ht.1.le
  rw [Real.norm_of_nonneg (gapCost_pos _ _)]
  refine (gapCost_le (slice_finite hu ht.1.le) (slice_finite hu' ht.1.le) hk).trans ?_
  rw [massCost_eq hk]
  exact add_le_add le_rfl hk.energy

theorem gap_primitive (hu : SphereEvolution u E) (hu' : SphereEvolution u' E)
    (h₀ : u 0 =ᵐ[volume] u' 0) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    (∫ v, trim R v * gap (u T) (u' T) v) = ∫ s in Ioc 0 T, ∫ v, reading R (u s) (u' s) v := by
  have hi := reading_time hu hu' hR T
  rw [integral_integral_swap (f := fun s v => reading R (u s) (u' s) v) hi]
  apply integral_congr_ae
  filter_upwards [(q_time hu T).prod_left_ae,(q_time hu' T).prod_left_ae,
    hu.equation T hT,hu'.equation T hT,h₀] with v hv hv' he he' h₀v
  let z := fun s => u s v - u' s v
  let J := fun s => Q sphereRate (u s) (u s) v - Q sphereRate (u' s) (u' s) v
  have h₁ : IntervalIntegrable (fun s => Q sphereRate (u s) (u s) v) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hv
  have h₂ : IntervalIntegrable (fun s => Q sphereRate (u' s) (u' s) v) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hv'
  have h : excess (z T) - excess (z 0) =
      ∫ r in (0:ℝ)..T, active (z r) * J r := by
    apply positive_chain hT (h₁.sub h₂)
    intro s hs
    unfold z
    rw [he s hs,he' s hs,intervalIntegral.integral_sub
      (Primitive.subinterval h₁ le_rfl hs.1 hs.2) (Primitive.subinterval h₂ le_rfl hs.1 hs.2)]
    abel
  rw [show excess (z 0) = 0 by simp [excess,z,h₀v],sub_zero,
    intervalIntegral.integral_of_le hT] at h
  change trim R v * excess (z T) = _
  rw [h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  exact (mul_assoc _ _ _).symm

structure Regular (u : ℝ → Velocity → ℝ) (E C a : ℝ) : Prop where
  solution : SphereEvolution u E
  energy : ∀ t, 0 ≤ t → E ≤ HSE.kineticEnergy (u t)
  bounds : ∀ t, 0 ≤ t → ∃ c A, TwoGaussians (u t) c C a A

theorem trimmed_gap (hu : Regular u E C a) (hu' : SphereEvolution u' E)
    (h₀ : u 0 =ᵐ[volume] u' 0) (hR : 0 < R) (hT : 0 ≤ T) :
    (∫ v, trim R v * gap (u T) (u' T) v) ≤
      (∫ s in (0:ℝ)..T, 2 * budget C a * gapCost (u s) (u' s)) +
      volume.real (Ioc 0 T) * (R⁻¹ * (budget C a * (1+E))) := by
  have h := hu.solution
  have hx := (reading_time h hu' hR.le T).integral_prod_left
  have hy := (gap_time h hu' T).const_mul (2 * budget C a)
  have hz : Integrable (fun _ => R⁻¹ * (budget C a * (1+E)))
      (volume.restrict (Ioc 0 T)) := integrable_const _
  rw [gap_primitive h hu' h₀ hR.le hT,intervalIntegral.integral_of_le hT,
    ← smul_eq_mul (volume.real (Ioc 0 T)),← setIntegral_const,← integral_add hy hz]
  refine integral_mono_ae hx (hy.add'' hz) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨_,_,hb⟩ := hu.bounds s hs.1.le
  exact reading_bound hR (slice_finite h hs.1.le) (slice_finite hu' hs.1.le)
    (h.kinetic s hs.1.le) (hu'.kinetic s hs.1.le) (hu.energy s hs.1.le) hb

theorem gap_limit (hf : Finite f) (hg : Finite g) (hk : KineticBound f E) :
    Tendsto (fun R => ∫ v, trim R v * gap f g v) atTop (𝓝 (gapCost f g)) := by
  refine tendsto_integral_filter_of_dominated_convergence (heavy (gap f g))
    (Eventually.of_forall fun R => ((trim_meas R).mul (hf.gap hg).meas).aestronglyMeasurable)
    ?_ (heavy_gap_int hf hg hk) ?_
  · filter_upwards [eventually_ge_atTop 0] with R hR
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (trim_pos hR v) (gap_pos _ _ v))]
    exact mul_le_mul_of_nonneg_right (min_le_right R (weight v)) (gap_pos _ _ _)
  filter_upwards with v
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (weight v)] with R hR
  simp only [trim,min_eq_right hR,heavy]

theorem gap_gronwall (hu : Regular u E C a) (hu' : SphereEvolution u' E)
    (h₀ : u 0 =ᵐ[volume] u' 0) (hT : 0 ≤ T) :
    gapCost (u T) (u' T) ≤ ∫ s in (0:ℝ)..T, 2 * budget C a * gapCost (u s) (u' s) := by
  have h := hu.solution
  have hl := gap_limit (slice_finite h hT) (slice_finite hu' hT) (h.kinetic T hT)
  have hr := (tendsto_inv_atTop_zero.mul_const (budget C a * (1+E))).const_mul
    (volume.real (Ioc 0 T))
  let X := ∫ s in (0:ℝ)..T, 2 * budget C a * gapCost (u s) (u' s)
  have hle := le_of_tendsto_of_tendsto hl (hr.const_add X)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hR => trimmed_gap hu hu' h₀ hR hT)
  simpa only [zero_mul,mul_zero,add_zero] using hle

end FengWangKac.Boltzmann.HSU
