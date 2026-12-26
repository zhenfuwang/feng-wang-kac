import FengWangKac.MovingLog
import FengWangKac.BernsteinTime
import FengWangKac.GeneratorIntegral

/-!
# The logarithmic generator on bounded energy sets

The generator on any smooth test is locally integrable, by localization
with a function of the conserved energy. For the logarithmic product,
each directed flux divergence is controlled by the inverse separation.
The resulting majorant is independent of the time of the reference law.
-/

noncomputable section
open MeasureTheory Real Set Metric InnerProductSpace
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {u : ℝ → Velocity → ℝ} {f : Velocity → ℝ} {t G H : ℝ}

/-- Energy localization commutes with the generator, so no growth
condition is needed on the smooth test. -/
theorem integrableOn_kacGenerator_lowEnergy {φ : Configuration N → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (K : ℝ) :
    IntegrableOn (kacGenerator φ) (lowEnergy K N) := by
  let g := fun x : ℝ => smoothTransition (K * N + 2 - x)
  have hg : ContDiff ℝ ∞ g := smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hk : HasCompactSupport (g ∘ energy (N := N)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (√(K * N + 2))) ?_
    intro V hV
    have he : energy V ≤ K * N + 2 :=
      le_of_not_gt fun h => hV (smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))
    rw [mem_closedBall, dist_zero_right]
    have hn := (norm_sq_le_energy V).trans he
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hn)).mpr hn
  have hi := (kacGenerator_integral ((g ∘ energy) * φ)
    ((hg.comp contDiff_energy).mul hφ) hk.mul_right).1
  refine hi.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem (lowEnergy_isCompact K N).measurableSet,
    ae_restrict_of_ae (kacGenerator_mul_energy_ae (hg.differentiable (by simp)) hφ)] with V hV he
  have hv : energy V ≤ K * N := hV
  have h1 : g (energy V) = 1 := smoothTransition.one_of_one_le (by linarith)
  rw [he, h1, one_mul]

theorem logTestDensity_mul (g : Velocity → ℝ) (F : Configuration N → ℝ)
    (V : Configuration N) :
    logTestDensity g F V = logTestDensity g (fun _ => 1) V * F V := by
  rw [logTestDensity, logTestDensity, mul_one, div_mul_eq_mul_div]

/-- The coefficient of the density in the logarithmic test is integrable
on each energy sublevel at every positive time. -/
theorem integrableOn_logTestDensity (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v) (ht : 0 < t) (he : LandauFluxEquationAt u t)
    (hJ : Differentiable ℝ (meanFlux (u t))) (K : ℝ) :
    IntegrableOn (logTestDensity (u t) (fun _ => 1)) (lowEnergy K N) := by
  have hi := integrableOn_kacGenerator_lowEnergy (N := N) (smooth_logTensor hu hp ht) K
  have hd := (smooth_density_slice hu ht).differentiable (by simp)
  have hj := (smooth_logTensor_rate hu hp ht).continuous.continuousOn.integrableOn_compact
    (lowEnergy_isCompact K N) (μ := volume)
  refine ((hi.add hj).div_const (N : ℝ)).congr ?_
  filter_upwards with V
  have heq : testTimeDerivative (fun r => logTensor (u r)) t V = ∑ i, meanDefect (u t) (V i) :=
    (he.log_tensor ht hd hp hJ V).deriv
  simp only [Pi.add_apply, heq, logTestDensity, mul_one]

namespace BoundedLog

private def directed (f : Velocity → ℝ) (v w : Velocity) :=
  velocityDivergence (fun x => collisionFlux f x w) v

private theorem generator_eq (hp : ∀ v, 0 < f v) (V : Configuration N) :
    kacGenerator (logTensor f) V = (∑ i, ∑ j ∈ Finset.Ioi i,
      (directed f (V i) (V j) + directed f (V j) (V i))) / N := by
  apply congrArg (· / (N : ℝ))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have h := pairGenerator_logTensor hp (Finset.mem_Ioi.mp hj).ne V
  have he : pairCost V (productScore f V) i j =
      ⟪collisionFlux f (V i) (V j), logGradient f (V i) - logGradient f (V j)⟫_ℝ :=
    real_inner_comm _ _
  rw [pairDefect_eq, he] at h
  exact add_right_cancel h

private theorem continuous_directed
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v) {v w : Velocity} (hv : v ≠ w) :
    ContinuousOn (fun t => directed (u t) v w) (Ioi 0) := by
  let F (t : ℝ) (x : Velocity) := collisionFlux (u t) x w
  intro t ht
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (t,v) := by
    have hz : ContDiffAt ℝ ∞ (fun z : ℝ × Velocity => z.2 - w) (t,v) :=
      (contDiff_snd.sub contDiff_const).contDiffAt
    have hs := smooth_score hu hp
    have hs' (x : Velocity) : ContDiffAt ℝ ∞
        (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (t,x) :=
      hs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩)
    have hg : ContDiffAt ℝ ∞ (fun z : ℝ × Velocity =>
        logGradient (u z.1) z.2 - logGradient (u z.1) w) (t,v) :=
      (hs' v).sub
        ((hs' w).comp (t,v)
          (f := fun z : ℝ × Velocity => (z.1,w)) (contDiff_fst.prodMk contDiff_const).contDiffAt)
    have hn := hz.norm ℝ (sub_ne_zero.mpr hv)
    have hn₀ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
    exact (hn.inv hn₀).smul
      (hg.sub (((hz.inner ℝ hg).div (hn.pow 2) (pow_ne_zero _ hn₀)).smul hz))
  suffices h : ContDiffAt ℝ ∞ (fun t => directed (u t) v w) t from
    h.continuousAt.continuousWithinAt
  unfold directed velocityDivergence
  refine ContDiffAt.sum fun k _ => ?_
  let q := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
  have hq := q.contDiff.contDiffAt.comp (t,v) hF
  have hder := ContDiffAt.fderiv (f := fun t x => F t x k) (m := ∞)
    hq (contDiffAt_const (c := v) (x := t)) (by simp)
  exact q.contDiff.contDiffAt.comp t
    ((toDual ℝ Velocity).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
      t hder)

private theorem ae_distinct (N : ℕ) :
    ∀ᵐ V : Configuration N ∂volume, ∀ i j : Fin N, i ≠ j → V i ≠ V j := by
  simp only [ae_all_iff]
  exact fun _ _ h => ae_velocities_ne h

theorem continuous_generator (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v) :
    ∀ᵐ V : Configuration N ∂volume,
      ContinuousOn (fun t => kacGenerator (logTensor (u t)) V) (Ioi 0) := by
  have h := ae_distinct N
  filter_upwards [h] with V hV
  refine ContinuousOn.congr (f := fun t => (∑ i, ∑ j ∈ Finset.Ioi i,
    (directed (u t) (V i) (V j) + directed (u t) (V j) (V i))) / N) ?_
      (fun t ht => generator_eq (hp t ht) V)
  apply ContinuousOn.div_const
  refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j hj => ?_
  have hne := hV i j (Finset.mem_Ioi.mp hj).ne
  exact (continuous_directed hu hp hne).add (continuous_directed hu hp hne.symm)

private def pairBound (K H : ℝ) (i j : Fin N) (V : Configuration N) :=
  3 * (30 * H * (K * N + K * N)) * ‖V i - V j‖⁻¹

private theorem pairBound_integrable (K H : ℝ) {i j : Fin N} (hij : i ≠ j) :
    IntegrableOn (pairBound K H i j) (lowEnergy K N) := by
  have hk := lowEnergy_isCompact K N
  have h₁ : IntegrableOn (fun _ => (1 : ℝ)) (lowEnergy K N) :=
    integrableOn_const hk.measure_ne_top
  have h₂ := integrableOn_inverse_square_separation hij hk
  have hi : IntegrableOn (fun V => ‖V i - V j‖⁻¹) (lowEnergy K N) := by
    have hm : Measurable (fun V : Configuration N => ‖V i - V j‖⁻¹) := by fun_prop
    refine (h₁.add h₂).mono' hm.aestronglyMeasurable ?_
    filter_upwards with V
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖V i - V j‖⁻¹), Pi.add_apply, ← inv_pow]
    nlinarith [sq_nonneg (‖V i - V j‖⁻¹ - 1/2)]
  exact hi.const_mul _

private theorem directed_le (hb : FluxBounds f G H) {K : ℝ} {V : Configuration N}
    (hV : V ∈ lowEnergy K N) {i j : Fin N} (hij : V i ≠ V j) :
    |directed f (V i) (V j)| ≤ pairBound K H i j V := by
  have hv (k : Fin N) : bracket (V k) ^ 2 ≤ K * N :=
    (Finset.single_le_sum (f := fun k => bracket (V k) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)).trans hV
  have hH := hb.hessian_nonneg
  refine (velocityDivergence_le (hb.differentiableAt_flux hij)).trans ?_
  unfold pairBound
  rw [mul_assoc (3 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
  refine (hb.flux_derivative_le hij).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (hv i) (hv j)) (by positivity)) (by positivity)

/-- A common local majorant for every positive-time logarithmic test. -/
theorem generator_majorant (N : ℕ) (K G H : ℝ) :
    ∃ B : Configuration N → ℝ, IntegrableOn B (lowEnergy K N) ∧
      ∀ f : Velocity → ℝ, (∀ v, 0 < f v) → FluxBounds f G H →
      ∀ᵐ V ∂volume.restrict (lowEnergy K N), ‖kacGenerator (logTensor f) V‖ ≤ B V := by
  refine ⟨fun V => (∑ i, ∑ j ∈ Finset.Ioi i,
    (pairBound K H i j V + pairBound K H j i V)) / N, ?_, ?_⟩
  · apply Integrable.div_const
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j hj => ?_
    have hij := (Finset.mem_Ioi.mp hj).ne
    exact (pairBound_integrable K H hij).add (pairBound_integrable K H hij.symm)
  intro f hp hb
  have h := ae_distinct N
  filter_upwards [ae_restrict_mem (lowEnergy_isCompact K N).measurableSet, ae_restrict_of_ae h]
    with V hV hinj
  rw [generator_eq hp, Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j hj => (abs_add_le _ _).trans ?_
  have hij := hinj i j (Finset.mem_Ioi.mp hj).ne
  exact add_le_add (directed_le hb hV hij) (directed_le hb hV hij.symm)


end BoundedLog
end FengWangKac
