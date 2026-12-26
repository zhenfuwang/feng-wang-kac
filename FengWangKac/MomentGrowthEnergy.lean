import FengWangKac.MomentGrowthKineticCutoff

/-!
# Energy conservation from mass and boundedness

The adjoint kinetic kernel cancels after symmetrization. The finite-time
Gaussian envelope permits the compact approximation to be removed on
each time interval, including its initial endpoint.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac

namespace MomentGrowth

open WeakTimeMass

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {g : Velocity → ℝ} {S : Velocity → DiffusionFrame}
  {K A α T r M B a : ℝ}

theorem kinetic_test_bound (hw : FluxWeight g B a) (hg : Continuous g)
    (hi : Integrable g) (hn : ∀ v, 0 ≤ g v)
    (hq : ∀ v p, Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * g w))
    (hσ : ∀ v p, frameQuadratic (S v) p = landauQuadratic g v p)
    (hα : 0 < α) (hu : ∀ v, g v ≤ A * exp (-α * ‖v‖ ^ 2)) (hr : 0 < r) (hM : 0 ≤ M)
    (he : ∀ v, |action g (kineticTest r) S v - action g (power 2) S v| ≤
      M * r * bracket v ^ 2) :
    ‖∫ v, g v * action g (kineticTest r) S v‖ ≤
      M * r * ∫ v : Velocity, bracket v ^ 2 * (A * exp (-α * ‖v‖ ^ 2)) := by
  obtain ⟨hi',hz⟩ := kinetic_zero hw hg hi hq hσ
  by_cases hj : Integrable (fun v => g v * action g (kineticTest r) S v)
  · rw [← sub_zero (∫ v, g v * action g (kineticTest r) S v),← hz,
      ← integral_sub hj hi',← integral_const_mul]
    refine norm_integral_le_of_norm_le ((gaussian_power 2 A hα).const_mul _)
      (ae_of_all _ fun v => ?_)
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (hn v),Real.norm_eq_abs]
    refine (mul_le_mul (hu v) (he v) (abs_nonneg _) ((hn v).trans (hu v))).trans_eq ?_
    ring
  · rw [integral_undef hj,norm_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun v =>
      mul_nonneg (sq_nonneg _) ((hn v).trans (hu v)))

def truncatedEnergy (f : ℝ → Velocity → ℝ) (t r : ℝ) := ∫ v, kineticTest r v * f t v

theorem continuous_energy (h : IsClassicalLandauSolution f σ)
    (hα : 0 < α) (hu : ∀ t ∈ Icc 0 T, ∀ v, f t v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    ContinuousOn (Function.uncurry (truncatedEnergy f)) (Icc 0 T ×ˢ univ) := by
  refine continuousOn_of_dominated
    (F := fun z : ℝ × ℝ => fun v => kineticTest z.2 v * f z.1 v)
    (fun z hz => ((kineticTest_smooth z.2).continuous.mul
      (continuous_slice h hz.1.1)).aestronglyMeasurable) ?_ (gaussian_power 2 A hα) ?_
  · intro z hz
    filter_upwards with v
    have hx : 0 ≤ massCutoff z.2 v := fluxCutoff_nonneg _ _
    have hp := h.nonneg z.1 hz.1.1 v
    rw [kineticTest,power,Real.norm_of_nonneg (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hp (fluxCutoff_le_one _ _)).trans
      (hu z.1 hz.1 v)) (sq_nonneg _)
  · filter_upwards with v
    have hx : Continuous (fun z : ℝ × ℝ => kineticTest z.2 v) :=
      continuous_const.mul ((fluxCutoff_smooth 2).continuous.comp (continuous_snd.smul continuous_const))
    exact hx.continuousOn.mul (h.continuous.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun _ hz => ⟨hz.1.1,mem_univ _⟩))

theorem scalar_kinetic_limit {X : ℝ → ℝ → ℝ} {G : ℝ}
    (hc : ContinuousOn (Function.uncurry X) (Icc 0 T ×ˢ univ)) (hT : 0 < T)
    (hd : ∀ r, 0 < r → r ≤ 1 → ∀ s ∈ Ioo 0 T,
      ∃ d : ℝ, HasDerivAt (fun t => X t r) d s ∧ ‖d‖ ≤ M * r * G) :
    X T 0 = X 0 0 := by
  have hlim (s : ℝ) (hs' : s ∈ Icc 0 T) :
      Tendsto (X s) (𝓝[>] 0) (𝓝 (X s 0)) :=
    (continuousOn_univ.mp (hc.comp (show Continuous (fun r : ℝ => (s,r)) from
      continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hs',mem_univ _⟩)) : Continuous (X s)).continuousWithinAt
  have hl : Tendsto (fun r => M * r * G * T) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h' : Continuous (fun r : ℝ => M * r * G * T) := by fun_prop
    simpa using (h'.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hz : |X T 0 - X 0 0| ≤ 0 := by
    refine le_of_tendsto_of_tendsto
      ((hlim T ⟨hT.le,le_rfl⟩).sub (hlim 0 ⟨le_rfl,hT.le⟩)).abs hl ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with r hr hr'
    have h₁ : ContinuousOn (fun s => X s r) (Icc 0 T) :=
      hc.comp (show Continuous (fun t : ℝ => (t,r)) from continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => ⟨h,mem_univ _⟩)
    exact scalar_change hT h₁ (hd r hr hr'.le)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)


theorem truncatedEnergy_zero (f : ℝ → Velocity → ℝ) (t : ℝ) :
    truncatedEnergy f t 0 = ∫ v, bracket v ^ 2 * f t v := by
  simp only [truncatedEnergy,kineticTest,massCutoff_zero,mul_one,power]

theorem energy_eq (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1)
    (hA : 0 < A) (hα : 0 < α) (hT : 0 < T)
    (hu : ∀ t ∈ Icc 0 T, ∀ v, f t v ≤ A * exp (-α * ‖v‖ ^ 2)) :
    (∫ v, bracket v ^ 2 * f T v) = ∫ v, bracket v ^ 2 * f 0 v := by
  obtain ⟨M,hM,happrox⟩ := kinetic_approximation
    (by positivity : 0 ≤ A * exp (α/3) / (α/3)) (by positivity : 0 < 2 * (α/3))
  let G := ∫ v : Velocity, bracket v ^ 2 * (A * exp (-α * ‖v‖ ^ 2))
  have hc := continuous_energy h hα hu
  rw [← truncatedEnergy_zero, ← truncatedEnergy_zero]
  refine scalar_kinetic_limit (M := M) (G := G) hc hT ?_
  intro r hr hr' s hs'
  change ∃ d, HasDerivAt (fun t => ∫ v, kineticTest r v * f t v) d s ∧ ‖d‖ ≤ M * r * G
  have hu' := hu s ⟨hs'.1.le,hs'.2.le⟩
  have hn := h.nonneg s hs'.1.le
  have hf := (h.space s hs'.1).continuous
  have hw := weight_of_upper hf hn hA hα hu'
  have hi := Integrable.of_integral_ne_zero ((hm s hs'.1).trans_ne one_ne_zero)
  refine ⟨_,compact_test h hs hs'.1 hw (kineticTest_smooth r) (kineticTest_compact hr),?_⟩
  exact kinetic_test_bound hw hf hi hn (h.coeff_integrable s hs'.1) (h.factor s hs'.1)
    hα hu' hr hM (happrox _ hw (h.coeff_integrable s hs'.1) _ (h.factor s hs'.1) r hr hr')

end MomentGrowth

open MomentGrowth

/-- Kinetic energy is conserved once mass and a uniform density bound
are available. No higher moment is required for the evolving solution. -/
theorem IsClassicalLandauSolution.energy_of_mass
    {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {a : InitialBounds} {K : ℝ} (h : IsClassicalLandauSolution f σ)
    (hi : InitialDensity a (f 0)) (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hK : 0 < K) (hm : ∀ t, 0 < t → (∫ v, f t v) = 1)
    (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K)
    (T : ℝ) (hT : 0 ≤ T) : (∫ v, ‖v‖ ^ 2 * f T v) = 3 := by
  rcases hT.eq_or_lt with rfl | hT
  · exact hi.energy
  obtain ⟨A,hA,α,hα,hu⟩ := h.local_upper_of_mass hi hK hm hb T hT.le
  have he := MomentGrowth.energy_eq h hs hm hA hα hT hu
  have ht := Integrable.of_integral_ne_zero ((hm T hT).trans_ne one_ne_zero)
  have h₀ : Integrable (fun v => ‖v‖ ^ 2 * f 0 v) :=
    Integrable.of_integral_ne_zero (hi.energy.trans_ne (by norm_num))
  have h₁ : Integrable (fun v => ‖v‖ ^ 2 * f T v) := by
    have he' := integrable_of_upper 2 (continuous_slice h hT.le) (h.nonneg T hT.le)
      hα (hu T ⟨hT.le,le_rfl⟩)
    refine (he'.sub' ht).congr (ae_of_all _ fun v => ?_)
    dsimp only
    rw [bracket_sq]
    ring
  simp only [bracket_sq,add_mul,one_mul] at he
  rw [integral_add ht h₁,integral_add hi.integrable h₀,hm T hT,hi.mass,hi.energy] at he
  exact add_left_cancel he

/-- The linear-in-time estimate with the mass identity as its only
conservation hypothesis. -/
theorem linear_moment_of_mass (a : InitialBounds) {K : ℝ} (hK : 0 < K)
    {k : ℕ} (hk : 4 ≤ k) :
    ∃ B > (0:ℝ), ∀ g σ, InitialDensity a (g 0) → IsClassicalLandauSolution g σ →
      ContDiffOn ℝ ∞ (Function.uncurry g) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, g t v) = 1) →
      (∀ t, 0 ≤ t → ∀ v, g t v ≤ K) →
      ∀ T, 0 ≤ T → Integrable (fun v => bracket v ^ k * g T v) ∧
        (∫ v, bracket v ^ k * g T v) ≤ B * (1+T) := by
  obtain ⟨B,hB,h⟩ := linear_moment_of_local_upper a hK hk
  refine ⟨B,hB,fun g σ hi hg hs hm hb => ?_⟩
  exact h g σ hi hg hs hm (fun t ht => hg.energy_of_mass hi hs hK hm hb t ht.le)
    (fun t ht => hb t ht.le) (hg.local_upper_of_mass hi hK hm hb)

end FengWangKac
