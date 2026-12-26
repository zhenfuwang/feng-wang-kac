import FengWangKac.ShortTailMoment

/-!
# Marginals of densities dominated by Gaussian products

A measure-preserving coordinate decomposition gives a density for the
pushforward, including the equivalence of integrability for arbitrary
measurable scalar tests. The input density only needs to be integrable.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortTail

variable {N M : ℕ} {L : ℝ} {G : Configuration N → ℝ}
variable {E : Type} [MeasureSpace E]

/-- The density of the image law under the observable X. -/
structure Marginal (G : Configuration N → ℝ) (X : Configuration N → E) (g : E → ℝ) : Prop where
  measurable : Measurable g
  integrable : Integrable g
  nonneg : ∀ᵐ x ∂volume, 0 ≤ g x
  mass : (∫ x, g x) = ∫ V, G V
  integrable_iff : ∀ φ : E → ℝ, Measurable φ →
    (Integrable (fun V => φ (X V) * G V) ↔ Integrable (fun x => φ x * g x))
  integral : ∀ φ : E → ℝ, Measurable φ →
    (∫ V, φ (X V) * G V) = ∫ x, φ x * g x

theorem marginal_of_split [SFinite (volume : Measure E)] (hL : 0 < L)
    (hi : Integrable G) (hn : ∀ᵐ V ∂volume, 0 ≤ G V)
    (X : Configuration N → E) (H : E → ℝ)
    (e : E × Configuration M ≃ᵐ Configuration N) (he : MeasurePreserving e)
    (hX : ∀ p, X (e p) = p.1)
    (hH : ∀ᵐ p ∂volume, G (e p) ≤ H p.1 * tensorDensity (reference L) p.2) :
    ∃ g : E → ℝ, Marginal G X g ∧ ∀ᵐ x ∂volume, g x ≤ H x := by
  let P := G ∘ e
  let g₀ (x : E) := ∫ W, P (x,W)
  have hp : Integrable P (volume.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hi
  have hm : AEStronglyMeasurable g₀ volume := hp.integral_prod_left.aestronglyMeasurable
  let g := hm.mk g₀
  have hg : g₀ =ᵐ[volume] g := hm.ae_eq_mk
  have hP : ∀ᵐ x ∂volume, ∀ᵐ W ∂volume, 0 ≤ P (x,W) :=
    Measure.ae_ae_of_ae_prod (he.quasiMeasurePreserving.ae hn)
  have hnp : ∀ᵐ x ∂volume, 0 ≤ g x := by
    filter_upwards [hg,hP] with x hx h
    rw [← hx]
    exact integral_nonneg_of_ae h
  have test (φ : E → ℝ) :
      (fun V => φ (X V) * G V) ∘ e = (fun p => φ p.1 * P p) := by
    funext p
    simp only [Function.comp_apply,hX,P]
  have avg (φ : E → ℝ) :
      (fun x => ∫ W, φ x * P (x,W)) =ᵐ[volume] fun x => φ x * g x := by
    filter_upwards [hg] with x hx
    rw [integral_const_mul,← hx]
  have iff_test (φ : E → ℝ) (hφ : Measurable φ) :
      Integrable (fun V => φ (X V) * G V) ↔ Integrable (fun x => φ x * g x) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding,test]
    change Integrable (fun p => φ p.1 * P p) (volume.prod volume) ↔ _
    constructor
    · intro h
      exact h.integral_prod_left.congr (avg φ)
    · intro h
      refine (integrable_prod_iff
        ((hφ.comp measurable_fst).aestronglyMeasurable.mul hp.aestronglyMeasurable)).mpr
        ⟨hp.prod_right_ae.mono (fun x hx => hx.const_mul (φ x)),h.norm.congr ?_⟩
      filter_upwards [hP,hg,hnp] with x h₁ h₂ h₃
      rw [norm_mul,Real.norm_of_nonneg h₃,← h₂]
      unfold g₀
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [h₁] with W hW
      change _ = ‖φ x * P (x,W)‖
      rw [norm_mul,Real.norm_of_nonneg hW]
  refine ⟨g,⟨hm.stronglyMeasurable_mk.measurable,hp.integral_prod_left.congr hg,hnp,
    ?_,iff_test,?_⟩,?_⟩
  · rw [← integral_congr_ae hg,← he.integral_comp' G]
    exact (integral_prod _ hp).symm
  · intro φ hφ
    by_cases h : Integrable (fun V => φ (X V) * G V)
    · have h' := (he.integrable_comp_emb e.measurableEmbedding).mpr h
      rw [test] at h'
      rw [← he.integral_comp' (fun V => φ (X V) * G V)]
      change (∫ p, ((fun V => φ (X V) * G V) ∘ e) p ∂volume.prod volume) = _
      rw [test,integral_prod _ h']
      exact integral_congr_ae (avg φ)
    · rw [integral_undef h,integral_undef (mt (iff_test φ hφ).mpr h)]
  · have hbound : ∀ᵐ x ∂volume, ∀ᵐ W ∂volume, P (x,W) ≤ H x * tensorDensity (reference L) W :=
      Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
        (p := fun p => P p ≤ H p.1 * tensorDensity (reference L) p.2) hH
    filter_upwards [hg,hbound,hp.prod_right_ae] with x hx hb hx'
    rw [← hx]
    refine (integral_mono_ae hx' ((tensorDensity_integrable (reference_integrable hL)).const_mul
      (H x)) hb).trans_eq ?_
    rw [integral_const_mul,tensorDensity_mass_one (reference_mass hL),mul_one]

end FengWangKac.ShortTail
