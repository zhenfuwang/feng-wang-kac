import FengWangKac.BoltzmannProfileDensity

/-! # Unbounded one- and two-label tests and integration of the unused velocities -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}

namespace Profile

theorem single_map (h : Profile F hf a b) (i : Fin n) :
    MeasurePreserving (fun V => V i) (weighted volume F) (weighted volume (singleDensity f a)) := by
  refine weighted_map h.particle.integrable_left h.particle.nonneg h.single_int
    (ae_of_all _ h.single_nonneg) (measurable_pi_apply i) ?_
  intro g hg
  exact (ratio_integral hf (fun V => g (V i))).symm.trans
    ((h.one i g hg).trans (single_change hf a g))

theorem pair_map (h : Profile F hf a b) (hi : i ≠ l) :
    MeasurePreserving (extract i l) (weighted volume F) (weighted volume (pairDensity f b)) := by
  refine weighted_map h.particle.integrable_left h.particle.nonneg h.pair_int
    (ae_of_all _ h.pair_nonneg) (continuous_extract i l).measurable ?_
  intro g hg
  exact (ratio_integral hf (fun V => g (extract i l V))).symm.trans
    ((h.two i l hi g hg).trans (pair_change hf b g))

theorem single_test (h : Profile F hf a b) (i : Fin n) {g : Velocity → ℝ} (hg : Measurable g) :
    (Integrable (fun V => F V * g (V i)) ↔ Integrable (fun v => singleDensity f a v * g v)) ∧
    (∫ V, F V * g (V i)) = ∫ v, singleDensity f a v * g v :=
  weighted_observable h.particle.integrable_left h.particle.nonneg h.single_int
    (ae_of_all _ h.single_nonneg) (h.single_map i) hg

theorem pair_test (h : Profile F hf a b) (hi : i ≠ l) {g : Pair → ℝ} (hg : Measurable g) :
    (Integrable (fun V => F V * g (extract i l V)) ↔
      Integrable (fun p => pairDensity f b p * g p)) ∧
    (∫ V, F V * g (extract i l V)) = ∫ p, pairDensity f b p * g p :=
  weighted_observable h.particle.integrable_left h.particle.nonneg h.pair_int
    (ae_of_all _ h.pair_nonneg) (h.pair_map hi) hg

theorem separated (h : Profile F hf a b) (hi : i ≠ l) :
    ∀ᵐ p ∂volume, (∫ y, F ((separate hi).symm (p,y))) = pairDensity f b p := by
  let J := F ∘ (separate hi).symm
  have hp := (separate_preserving hi).symm
  have hj : Integrable J ((volume : Measure Pair).prod volume) :=
    (hp.integrable_comp_emb (separate hi).symm.measurableEmbedding).mpr h.particle.integrable_left
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hj.integral_prod_left h.pair_int ?_
  intro S hS _
  let g := S.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hS
  have he := (h.pair_test hi hg).2
  have hx : Integrable (fun z : Pair × Others i l => J z * g z.1) (volume.prod volume) := by
    simp_rw [mul_comm (J _)]
    refine hj.bdd_mul (hg.comp measurable_fst).aestronglyMeasurable ⟨1,fun z => ?_⟩
    by_cases h' : z.1 ∈ S <;> simp [g,h']
  rw [← hp.integral_comp' (fun V => F V * g (extract i l V))] at he
  have hu (z : Pair × Others i l) : extract i l ((separate hi).symm z) = z.1 := by
    rw [← separate_fst hi,MeasurableEquiv.apply_symm_apply]
  simp only [hu] at he
  change (∫ z : Pair × Others i l, J z * g z.1 ∂volume.prod volume) = _ at he
  rw [integral_prod _ hx] at he
  have hc (p : Pair) (v : Pair → ℝ) : v p * g p = S.indicator v p := by
    by_cases hs : p ∈ S <;> simp [g,hs]
  rw [← integral_indicator hS,← integral_indicator hS]
  simp_rw [← hc]
  simp_rw [integral_mul_const] at he
  exact he

end Profile
end FengWangKac.Boltzmann
