import FengWangKac.KacTestLinear
import FengWangKac.KacResolventConvex
import FengWangKac.ParticleFisherSpace

/-!
# The master equation in a finite radial measure

A strictly positive radial weight transfers null sets in both directions.
Smooth compact tests and their images under the generator belong to the
weighted L¹ space. A pointwise bound on the weight at infinity is not
needed for these two integrability statements.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace FengWangKac

structure RadialWeight (N : ℕ) where
  w : ℝ → ℝ
  smooth : ContDiff ℝ ∞ w
  positive : ∀ s, 0 ≤ s → 0 < w s
  integrable : Integrable (w ∘ energy (N := N))

namespace RadialWeight
variable {N : ℕ} (W : RadialWeight N)

def density : Configuration N → ℝ := W.w ∘ energy

def law : Measure (Configuration N) := ParticleFisher.law W.density

instance : IsFiniteMeasure W.law := ParticleFisher.finite_law W.integrable

theorem pos (V : Configuration N) : 0 < W.density V :=
  W.positive _ ((Nat.cast_nonneg N).trans (energy_ge_count V))

theorem nonneg : ∀ᵐ V ∂volume, 0 ≤ W.density V := ae_of_all _ fun V => (W.pos V).le

theorem law_ac : W.law ≪ volume := withDensity_absolutelyContinuous _ _

theorem ae_iff {P : Configuration N → Prop} : (∀ᵐ V ∂W.law, P V) ↔ ∀ᵐ V ∂volume, P V := by
  unfold law ParticleFisher.law
  have hm : Measurable W.density := (W.smooth.comp contDiff_energy).continuous.measurable
  rw [ae_withDensity_iff hm.ennreal_ofReal]
  exact ⟨fun h => h.mono fun V hv => hv (ENNReal.ofReal_pos.mpr (W.pos V)).ne',
    fun h => h.mono fun _ hv _ => hv⟩

theorem volume_ac : (volume : Measure (Configuration N)) ≪ W.law := by
  exact Measure.ae_le_iff_absolutelyContinuous.mp fun _ => W.ae_iff.mp

theorem integral (f : Configuration N → ℝ) :
    (∫ V, f V ∂W.law) = ∫ V, f V * W.density V :=
  ParticleFisher.integral_law W.integrable W.nonneg f

theorem integrable_iff {f : Configuration N → ℝ} :
    Integrable f W.law ↔ Integrable (fun V => f V * W.density V) := by
  have hm : Measurable W.density := (W.smooth.comp contDiff_energy).continuous.measurable
  rw [law,ParticleFisher.law,
    integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun V => ENNReal.toReal_ofReal (W.pos V).le, smul_eq_mul, mul_comm (W.density _)]

theorem test_integrable (x : KacTest.space N) : Integrable x.val W.law :=
  (KacTest.smooth x).continuous.integrable_of_hasCompactSupport (KacTest.compact x)

theorem generator_integrable (x : KacTest.space N) : Integrable (kacGenerator x.val) W.law :=
  W.integrable_iff.mpr (kacGenerator_integral_weighted
    (KacTest.smooth x) (KacTest.compact x) W.smooth).1

/-- The test evaluated in the weighted space. -/
def test : KacTest.space N →ₗ[ℝ] Lp ℝ 1 W.law where
  toFun x := (W.test_integrable x).toL1 _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The differential expression on the same domain of tests. -/
def generator : KacTest.space N →ₗ[ℝ] Lp ℝ 1 W.law where
  toFun x := (W.generator_integrable x).toL1 _
  map_add' x y := by
    have h := KacTest.generator_linear (KacTest.smooth x) (KacTest.smooth y) 1
    rw [one_smul,one_smul] at h
    apply Lp.ext
    exact (W.generator_integrable (x+y)).coeFn_toL1.trans
      ((h.filter_mono W.law_ac.ae_le).trans (((W.generator_integrable x).add
        (W.generator_integrable y)).coeFn_toL1.symm))
  map_smul' a x := by
    have h := KacTest.generator_linear (KacTest.smooth x) (ψ := 0) contDiff_const a
    have hz : kacGenerator (0 : Configuration N → ℝ) = 0 := by
      funext V
      simp [kacGenerator,kacPairFlux,coulomb,particleDivergence,particleGradient,gradient]
    rw [add_zero,hz,add_zero] at h
    apply Lp.ext
    exact (W.generator_integrable (a • x)).coeFn_toL1.trans
      ((h.filter_mono W.law_ac.ae_le).trans ((W.generator_integrable x).smul a).coeFn_toL1.symm)

end RadialWeight
end FengWangKac
