import FengWangKac.ParticleMollifierSquare

/-!
# Strong L² convergence of particle mollification

Pointwise convergence alone does not control escape of mass. Jensen's
inequality supplies a majorant built out of the mollified square. Its
integral agrees with the integral of the limit, so truncating against
that limit reduces the argument to ordinary dominated convergence.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology

namespace FengWangKac

/-- A version of dominated convergence with a varying, mass-convergent majorant. -/
theorem tendsto_integral_zero_of_varying_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {R Z : ℕ → X → ℝ} {g : X → ℝ} (hR : ∀ n, Integrable (R n) μ)
    (hZ : ∀ n, Integrable (Z n) μ) (hg : Integrable g μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ g x) (hb : ∀ n, ∀ᵐ x ∂μ, 0 ≤ R n x ∧ R n x ≤ Z n x)
    (hr : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 0))
    (hz : ∀ᵐ x ∂μ, Tendsto (fun n => Z n x) atTop (𝓝 (g x)))
    (hm : Tendsto (fun n => ∫ x, Z n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n => ∫ x, R n x ∂μ) atTop (𝓝 0) := by
  let T := fun n x => min (Z n x - R n x) (g x)
  have hi (n : ℕ) : Integrable (T n) μ := ((hZ n).sub (hR n)).inf hg
  have hl : Tendsto (fun n => ∫ x, T n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g (fun n => (hi n).aestronglyMeasurable)
      hg ?_ ?_
    · intro n
      filter_upwards [hn,hb n] with x hx he
      rw [Real.norm_of_nonneg (le_min (sub_nonneg.mpr he.2) hx : 0 ≤ T n x)]
      exact min_le_right _ _
    · filter_upwards [hr,hz] with x hx he
      simpa only [T,sub_zero,min_self] using
        (he.sub hx).min (tendsto_const_nhds (x := g x))
  have hsub := hm.sub hl
  rw [sub_self] at hsub
  refine squeeze_zero (fun n => integral_nonneg_of_ae ((hb n).mono fun _ hx => hx.1))
    (fun n => ?_) hsub
  have h : (∫ x, T n x ∂μ) ≤ ∫ x, Z n x - R n x ∂μ :=
    integral_mono (hi n) ((hZ n).sub (hR n)) fun _ => min_le_left _ _
  rw [integral_sub (hZ n) (hR n)] at h
  exact le_sub_comm.mp h

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Configuration N → E}

theorem particleMollify_error_integrable (hg : MemLp g 2 volume) (n : ℕ) :
    Integrable (fun V => ‖particleMollify n g V - g V‖ ^ 2) := by
  have he := (particleMollify_memLp hg n).sub hg
  exact (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mp he

/-- The mollified functions converge in the integrated square norm on
the entire configuration space. No global L¹ hypothesis is imposed. -/
theorem particleMollify_tendsto_L2 [CompleteSpace E] (hg : MemLp g 2 volume) :
    Tendsto (fun n => ∫ V, ‖particleMollify n g V - g V‖ ^ 2) atTop (𝓝 0) := by
  let q (V : Configuration N) := ‖g V‖ ^ 2
  let Z := fun n V => 2 * (particleMollify n q V + q V)
  have hq : Integrable q :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hi (n : ℕ) : Integrable (Z n) :=
    ((particleMollify_integrable hq n).add hq).const_mul 2
  refine tendsto_integral_zero_of_varying_bound (particleMollify_error_integrable hg)
    hi (hq.const_mul 4) (ae_of_all _ fun V => mul_nonneg (by norm_num) (sq_nonneg _))
    ?_ ?_ ?_ ?_
  · intro n
    filter_upwards with V
    refine ⟨sq_nonneg _,?_⟩
    have hm : ‖particleMollify n g V‖ ^ 2 ≤ particleMollify n q V :=
      particleMollify_sq_pointwise hg n V
    change _ ≤ 2 * (particleMollify n q V + ‖g V‖ ^ 2)
    linarith only [hm,pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (particleMollify n g V) (g V)) 2,
      sq_nonneg (‖particleMollify n g V‖ - ‖g V‖)]
  · filter_upwards [particleMollify_ae_tendsto (hg.locallyIntegrable (by norm_num))] with V hv
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hv.sub (tendsto_const_nhds (x := g V))).norm.pow 2)
  · filter_upwards [particleMollify_ae_tendsto hq.locallyIntegrable] with V hv
    rw [show 4 * q V = 2 * (q V + q V) by ring]
    exact tendsto_const_nhds.mul (hv.add tendsto_const_nhds)
  · apply tendsto_const_nhds.congr
    intro n
    unfold Z
    rw [integral_const_mul,integral_const_mul,integral_add (particleMollify_integrable hq n) hq,
      particleMollify_integral hq]
    ring

end FengWangKac
