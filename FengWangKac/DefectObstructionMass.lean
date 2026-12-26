import FengWangKac.DefectObstructionKernel
import FengWangKac.CollisionIntegrability
import FengWangKac.FluxRewriteScore
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A low-energy law with nonintegrable angular singularities

On a ball of diameter proportional to s, the product of the leading
defect and the inverse-square law is of order s⁻³. Such balls shrink
to a single velocity, so integrability would force their integrals to
vanish. Separate balls detect the two signs of the spherical harmonic.
-/

noncomputable section
open MeasureTheory Real Set Metric Filter
open scoped Topology InnerProductSpace

namespace FengWangKac.DefectObstruction

/-- A two-particle law before normalization. -/
def raw : Configuration 2 → ℝ :=
  (lowEnergy 5 2).indicator (fun V => (‖V 0 - V 1‖ ^ 2)⁻¹)

theorem raw_integrable : Integrable raw :=
  (integrableOn_inverse_square_separation (i := 0) (j := 1) (by decide)
    (lowEnergy_isCompact 5 2)).integrable_indicator (lowEnergy_isCompact 5 2).measurableSet

theorem raw_nonneg (V) : 0 ≤ raw V :=
  indicator_nonneg (fun _ _ => by positivity) V

theorem raw_support : Function.support raw ⊆ lowEnergy 5 2 :=
  support_indicator_subset

private theorem shrinking_balls {g : Velocity → ℝ} (hi : Integrable g)
    {u w : Velocity} {d k : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hl : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ v ∈ ball (w + s • u) (s * d),
      k / s ^ 3 ≤ g v) : False := by
  let A := fun s : ℝ => ball (w + s • u) (s * d)
  have ht : Tendsto (volume ∘ A) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ =>
        ENNReal.ofReal (s * d) ^ 3 * ENNReal.ofReal (π * 4 / 3)) := by
      exact (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp
        ((ENNReal.continuous_pow 3).comp (ENNReal.continuous_ofReal.comp
          (continuous_id.mul continuous_const)))
    simp only [A, Function.comp_def, EuclideanSpace.volume_ball_fin_three]
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt
      (x := (0:ℝ)) (s := Ioi (0:ℝ))
  have hlim := hi.tendsto_setIntegral_nhds_zero ht
  have hb : 0 < d ^ 3 * (π * 4 / 3) * k := by positivity
  have hgt : ∀ᶠ s : ℝ in 𝓝[>] 0, d ^ 3 * (π * 4 / 3) * k ≤ ∫ v in A s, g v := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
      (show (0:ℝ) < 1/2 by norm_num))] with s hs hs'
    change 0 < s at hs
    have he : volume.real (A s) = (s*d) ^ 3 * (π * 4 / 3) := by
      unfold A
      rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_pos hs hd).le,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
    have hle : (∫ _ : Velocity in A s, k / s ^ 3) ≤ ∫ v in A s, g v :=
      setIntegral_mono_on (integrableOn_const measure_ball_ne_top)
        hi.integrableOn measurableSet_ball (hl s hs (le_of_lt hs'))
    rw [setIntegral_const, smul_eq_mul, he] at hle
    refine le_trans (le_of_eq ?_) hle
    field_simp
  exact hb.not_ge (ge_of_tendsto hlim hgt)

private def angular (σ : ℝ) (z : Velocity) : ℝ :=
  σ * leading z * (‖z‖ ^ 2)⁻¹

private theorem rescale (σ : ℝ) {s : ℝ} (hs : 0 < s) (z : Velocity) :
    angular σ (s • z) = angular σ z / s ^ 3 := by
  by_cases hz : z = 0
  · simp [hz, angular, leading]
  have hn := norm_pos_iff.mpr hz
  simp only [angular, leading, norm_smul, Real.norm_of_nonneg hs.le, real_inner_smul_left]
  field_simp

private theorem low_energy_pair {V : Configuration 2} (h₀ : ‖V 0‖ ≤ 2) (h₁ : ‖V 1‖ ≤ 2) :
    V ∈ lowEnergy 5 2 := by
  change energy V ≤ 5 * (2 : ℕ)
  rw [energy, Fin.sum_univ_two, bracket_sq, bracket_sq]
  norm_num
  nlinarith [norm_nonneg (V 0), norm_nonneg (V 1)]

private theorem signed_raw {σ : ℝ} {u : Velocity} (hu : ‖u‖ = 1)
    (ha : 0 < angular σ u) :
    ¬ Integrable (fun V => max 0 (σ * leading (V 0 - V 1) * raw V)) := by
  intro hi
  have hm := (volume_preserving_finTwoArrow Velocity).symm
  have hprod : Integrable (fun p : Velocity × Velocity =>
      max 0 (σ * leading (p.1-p.2) * raw (MeasurableEquiv.finTwoArrow.symm p)))
      (volume.prod volume) := hm.integrable_comp_of_integrable hi
  obtain ⟨w,hw',hw⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0:Velocity) zero_lt_one).ne' (ae_restrict_of_ae hprod.prod_left_ae)
  rw [mem_ball, dist_zero_right] at hw'
  have hne : ‖u‖ ≠ 0 := hu.trans_ne one_ne_zero
  have hc : ContinuousAt (angular σ) u := by
    unfold angular leading
    fun_prop (disch := positivity)
  have hlocal : ∀ᶠ z in 𝓝 u, angular σ u / 2 < angular σ z ∧ ‖z‖ < 2 :=
    (hc.eventually (lt_mem_nhds (half_lt_self ha))).and
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (by change ‖u‖ < 2; rw [hu]; norm_num)))
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hlocal
  refine shrinking_balls hw (w := w) (u := u) hd (half_pos ha) ?_
  intro s hs hs' v hv
  let z := s⁻¹ • (v-w)
  have he : v-w = s • z := (smul_inv_smul₀ hs.ne' _).symm
  have hz : z ∈ ball u d := by
    rw [mem_ball, dist_eq_norm] at hv ⊢
    rw [show v - (w + s • u) = s • (z - u) by rw [smul_sub, ← he]; abel,
      norm_smul, Real.norm_of_nonneg hs.le] at hv
    exact (mul_lt_mul_iff_right₀ hs).mp hv
  obtain ⟨hl,hz'⟩ := hball hz
  have hdist : ‖v-w‖ ≤ 1 := by
    rw [he, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith
  have hv₂ : ‖v‖ ≤ 2 := by
    have hh := norm_add_le (v-w) w
    rw [sub_add_cancel] at hh
    linarith
  have hmem : MeasurableEquiv.finTwoArrow.symm (v,w) ∈ lowEnergy 5 2 :=
    low_energy_pair hv₂ (hw'.le.trans one_le_two)
  apply le_trans (div_le_div_of_nonneg_right hl.le (by positivity : 0 ≤ s ^ 3))
  rw [← rescale σ hs z, ← he, raw, indicator_of_mem hmem]
  exact le_max_right _ _

theorem positive_raw :
    ¬ Integrable (fun V => max 0 (1 * leading (V 0 - V 1) * raw V)) := by
  apply signed_raw norm_axis
  norm_num [angular, leading, real_inner_self_eq_norm_sq]

theorem negative_raw :
    ¬ Integrable (fun V => max 0 (-1 * leading (V 0 - V 1) * raw V)) := by
  let u : Velocity := EuclideanSpace.single 1 1
  have hu : ‖u‖ = 1 := by simp [u]
  apply signed_raw hu
  have hu' : ⟪u,axis⟫_ℝ = 0 := by rw [real_inner_comm, axis, EuclideanSpace.inner_single_right]; simp
  norm_num [angular, leading, hu, hu']

end FengWangKac.DefectObstruction
