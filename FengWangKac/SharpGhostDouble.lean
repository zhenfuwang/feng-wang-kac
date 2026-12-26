import FengWangKac.SharpGhostSwap
import FengWangKac.SharpGhostDominated
import FengWangKac.SharpGhostScale

/-!
# The auxiliary ghost inequality before averaging the independent copy
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}


theorem nonneg_fubini [SFinite ν] {f : α × β → ℝ}
    (hm : AEStronglyMeasurable f (μ.prod ν)) (hp : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, 0 ≤ f (x,t))
    (hi : ∀ᵐ x ∂μ, Integrable (fun t => f (x,t)) ν)
    (hh : Integrable (fun x => ∫ t, f (x,t) ∂ν) μ) : Integrable f (μ.prod ν) := by
  refine (integrable_prod_iff hm).mpr ⟨hi,hh.congr ?_⟩
  filter_upwards [hp] with x hx
  exact integral_congr_ae (hx.mono fun t ht => (Real.norm_of_nonneg ht).symm)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : β → Fin n → α → E} {W : Fin n → α → ℝ}
  {R : β → (Fin n → α) → ℝ}

theorem double_integral
    (hX : ∀ᵐ X ∂law μ n, Sample ν U W r X)
    (hu : StronglyMeasurable (fun z : (Fin n → α) × β => value (U z.2) z.1))
    (hm : Measurable (fun z : (Fin n → α) × β => R z.2 z.1))
    (hp : ∀ᵐ z ∂(law μ n).prod ν, 0 ≤ R z.2 z.1)
    (hi : Integrable (fun z => R z.2 z.1) ((law μ n).prod ν))
    (hw : Integrable (scaleSum W) (law μ n))
    (hh : Integrable (fun X => (∫ t, R t X ∂ν) * scaleSum W X) (law μ n))
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun z => left (U z.2) (R z.2) a z.1) ((doubleLaw μ n).prod ν) ∧
      (∫ z, left (U z.2) (R z.2) a z.1 ∂(doubleLaw μ n).prod ν) ≤
        (∫ X, (∫ t, R t X ∂ν) * scaleSum W X ∂law μ n) +
          ((∫ z, R z.2 z.1 ∂(law μ n).prod ν) + 2 + 2*symCost r) * ∫ X, scaleSum W X ∂law μ n := by
  have hX₁ : ∀ᵐ z ∂doubleLaw μ n, Sample ν U W r z.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae hX
  have hX₂ : ∀ᵐ z ∂doubleLaw μ n, Sample ν U W r z.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hX
  have hp' := Measure.ae_ae_of_ae_prod hp
  have hgood : ∀ᵐ z ∂doubleLaw μ n,
      Integrable (fun t => left (U t) (R t) a z) ν ∧
      (∑ s, averagedLeft ν U R a (exchange s z)) ≤
        ∑ s, averagedRight ν W R r (exchange s z) := by
    have hf : ∀ᵐ z ∂doubleLaw μ n, ∀ s, ∀ᵐ t ∂ν, 0 ≤ R t (mix s z.1 z.2) :=
      ae_all_iff.mpr fun s => (mix_law s).quasiMeasurePreserving.ae hp'
    have hi' : ∀ᵐ z ∂doubleLaw μ n, ∀ s, Integrable (fun t => R t (mix s z.1 z.2)) ν :=
      ae_all_iff.mpr fun s => (mix_law s).quasiMeasurePreserving.ae hi.prod_right_ae
    have hv (X : Fin n → α) : StronglyMeasurable (fun t => value (U t) X) :=
      hu.comp_measurable (measurable_const.prodMk measurable_id)
    filter_upwards [hX₁,hX₂,hf,hi'] with z hx hy hz hi
    exact swap_bound hx hy hz hi (fun s =>
      (((hv _).sub (hv _)).norm.measurable.pow_const 2).aemeasurable) ha hr har
  have hme : StronglyMeasurable
      (fun z : ((Fin n → α) × (Fin n → α)) × β => left (U z.2) (R z.2) a z.1) := by
    have hu₁ : StronglyMeasurable (fun z : ((Fin n → α) × (Fin n → α)) × β =>
        value (U z.2) z.1.1) :=
      hu.comp_measurable (measurable_fst.fst.prodMk measurable_snd)
    have hu₂ : StronglyMeasurable (fun z : ((Fin n → α) × (Fin n → α)) × β =>
        value (U z.2) z.1.2) :=
      hu.comp_measurable (measurable_fst.snd.prodMk measurable_snd)
    exact (((hm.comp (measurable_fst.fst.prodMk measurable_snd)).pow_const a).mul
      ((hu₁.sub hu₂).norm.measurable.pow_const 2)).stronglyMeasurable
  have hnn : ∀ᵐ z ∂doubleLaw μ n, ∀ᵐ t ∂ν, 0 ≤ left (U t) (R t) a z := by
    have hf : ∀ᵐ z ∂doubleLaw μ n, ∀ᵐ t ∂ν, 0 ≤ R t z.1 :=
      measurePreserving_fst.quasiMeasurePreserving.ae hp'
    filter_upwards [hf] with z hz
    exact hz.mono fun t ht => mul_nonneg (rpow_nonneg ht _) (sq_nonneg _)
  obtain ⟨hgi,hge⟩ := scale_integral hi.integral_prod_left hw hh (symCost r)
  obtain ⟨hfi,hfe⟩ := signed_domination (f := averagedLeft ν U R a)
    (g := averagedRight ν W R r) hme.integral_prod_right'.measurable.aemeasurable
    (hnn.mono fun _ hz => integral_nonneg_of_ae hz) hgi (hgood.mono fun _ hz => hz.2)
  have hid := nonneg_fubini hme.aestronglyMeasurable hnn (hgood.mono fun _ hz => hz.1) hfi
  refine ⟨hid,?_⟩
  rw [integral_prod _ hid]
  rw [integral_prod _ hi]
  exact hfe.trans_eq hge

end FengWangKac.Sharp.Ghost
