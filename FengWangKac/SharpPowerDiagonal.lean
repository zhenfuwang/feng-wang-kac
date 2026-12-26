import FengWangKac.SharpPowerSpatial
import FengWangKac.SharpPowerVarying

/-!
# Removing the diagonal cutoff

An exterior radial transition and the diagonal cutoff can be removed
in one limit. The integrated majorant for the diagonal gradient tends
to zero independently of time.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

variable {N : ℕ} {F G w : Configuration N → ℝ}
  {A U : Configuration N → Configuration N} {p v M a D B : ℝ}
  {K : Set (Configuration N)}

theorem low_sub (B : ℝ) (N : ℕ) : lowEnergy B N ⊆ lowEnergy (B + 1) N := by
  intro V h
  exact le_trans h (mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1) (Nat.cast_nonneg N))

theorem integral_indicate (h : lowEnergy B N ⊆ K) (f : Configuration N → ℝ) :
    (∫ V in K, (lowEnergy B N).indicator f V) = ∫ V in lowEnergy B N, f V := by
  rw [setIntegral_indicator measurableSet_lowEnergy,inter_eq_right.mpr h]

theorem spatial_eq {χ : Configuration N → ℝ} (hk : tsupport χ ⊆ K)
    (F G : Configuration N → ℝ) (p : ℝ) :
    spatial (tsupport χ) χ F G p = ∫ V in K, χ V * powerDensity F G p V := by
  have he (J : Set (Configuration N)) (hj : tsupport χ ⊆ J) :
      (∫ V in J, χ V * powerDensity F G p V) = ∫ V, χ V * powerDensity F G p V := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro V hv
    rw [show χ V = 0 from by_contra fun h => hv (hj (subset_tsupport _ h)),zero_mul]
  exact (he _ (Subset.refl _)).trans (he _ hk).symm

theorem spatial_endpoint (hn : 0 < N) (h : lowEnergy B N ⊆ K)
    (hi : IntegrableOn (powerDensity F G p) K) (hk : lowEnergy (B + 1) N ⊆ K) :
    Tendsto (fun n => spatial (tsupport (mask B n)) (mask B n) F G p)
      atTop (𝓝 (truncatedPower F G B p)) := by
  unfold truncatedPower
  simp_rw [spatial_eq ((mask_support hn B _).trans hk), ← integral_indicate h]
  refine tendsto_integral_of_dominated_convergence (fun V => ‖powerDensity F G p V‖)
    (fun n => (mask_smooth B n).continuous.aestronglyMeasurable.mul
      hi.aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    filter_upwards with V
    have hr := mask_range B n V
    rw [norm_mul,Real.norm_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  · filter_upwards [ae_restrict_of_ae (mask_limit B)] with V hv
    exact tendsto_const_nhds.congr' (hv.mono fun n h' => by
      dsimp only; rw [h']; by_cases hV : V ∈ lowEnergy B N <;> simp [hV])

theorem Spatial.production_limit (h : Spatial F G A U w K D a M) (hK : IsCompact K)
    (hk : lowEnergy B N ⊆ K) (hp : p ∈ Icc 1 2) (hv : ‖v‖ ≤ D) :
    let X := fun n => production (mask B n) F G A U w p v
    (∀ n, IntegrableOn (X n) K) ∧
    Tendsto (fun n => ∫ V in K, X n V) atTop
      (𝓝 (∫ V in lowEnergy B N, powerRateDensity F G (A - U) U w p v V)) ∧
    ∀ n, (∫ V in K, constant M * diagonalEnergy n V) ≤ 1 →
      |∫ V in K, X n V| ≤ 2 * budget K a M F A + 1 := by
  let X := fun n => production (mask B n) F G A U w p v
  let Y := fun V => 2 * major M A V
  let R := fun n (V : Configuration N) => constant M * diagonalEnergy n V
  let Z := fun n V => Y V + R n V
  let f := (lowEnergy B N).indicator (powerRateDensity F G (A - U) U w p v)
  have hY : IntegrableOn Y K := h.major_integrable.const_mul 2
  have hR (n) : IntegrableOn (R n) K := (diagonalCutoff_energy_integrable hK n).const_mul _
  have hZ (n) : IntegrableOn (Z n) K := hY.add (hR n)
  have hl : Tendsto (fun n => ∫ V in K, R n V) atTop (𝓝 0) := by
    simpa only [R,diagonalEnergy,integral_const_mul,mul_zero] using
      (diagonalCutoff_energy_tendsto hK).const_mul (constant M)
  have he (n) : (∫ V in K, Z n V) = (∫ V in K, Y V) + ∫ V in K, R n V :=
    integral_add hY (hR n)
  have hb (n) : ∀ᵐ V ∂volume.restrict K, |X n V| ≤ Z n V :=
    (h.bound _ hp _ hv).mono fun _ hx => hx.production A B n
  have ht : ∀ᵐ V ∂volume.restrict K, Tendsto (fun n => X n V) atTop (𝓝 (f V)) := by
    filter_upwards [ae_restrict_of_ae (mask_limit B)] with V hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx,mask_flux_zero B V (A V)] with n hn hr
    dsimp only [X]
    rw [production,hn,hr,mul_zero,sub_zero]
    by_cases hV : V ∈ lowEnergy B N <;> simp [f,hV]
  have hz : ∀ᵐ V ∂volume.restrict K, Tendsto (fun n => Z n V) atTop (𝓝 (Y V)) := by
    filter_upwards with V
    apply tendsto_const_nhds.congr'
    filter_upwards [diagonalEnergy_eventually_zero V] with n hn
    dsimp only [Z,R]
    rw [hn.1,mul_zero,add_zero]
  have hj : Tendsto (fun n => ∫ V in K, Z n V) atTop (𝓝 (∫ V in K, Y V)) := by
    simp_rw [he]
    simpa only [add_zero] using (tendsto_const_nhds (x := ∫ V in K, Y V)).add hl
  obtain ⟨hi,hlim⟩ := varying_bound (f := X)
    (fun n => h.production_measurable hp hv (mask_smooth B n)) ht hZ hY hz hb hj
  refine ⟨hi,?_,?_⟩
  · rw [← integral_indicate hk]
    exact hlim
  · intro n hn
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hi n).abs (hZ n) (hb n)).trans ?_)
    rw [he]
    unfold Y
    rw [integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h.major_bound (by norm_num)) hn

end FengWangKac.Sharp.PowerLocal
