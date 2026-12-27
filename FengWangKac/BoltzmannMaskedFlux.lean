import FengWangKac.BoltzmannLogSquare
import FengWangKac.BoltzmannJumpTest

/-! # A reversible weight in the entropy identity and its dissipation gain -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {F G P : α → ℝ} {J : Jump μ}
variable {x y a b d : ℝ}

namespace Jump

structure Mask (J : Jump μ) (P : α → ℝ) : Prop where
  measurable : Measurable P
  range : ∀ v, P v ∈ Icc 0 1
  invariant : ∀ z, P (J.target z) = P z.1

theorem Mask.one (J : Jump μ) : Mask J (fun _ => 1) :=
  ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩,fun _ => rfl⟩

theorem Mask.integrable {H : α × Direction → ℝ} (hp : Mask J P) (hi : Integrable H J.law) :
    Integrable (fun z => P z.1 * H z) J.law :=
  hi.bdd_mul (hp.measurable.comp measurable_fst).aestronglyMeasurable
    ⟨1,fun z => (Real.norm_of_nonneg (hp.range z.1).1).trans_le (hp.range z.1).2⟩

theorem Mask.balance (hp : Mask J P) (h : J.FiniteTerms F G) (hg : ∀ a, 0 < G a) :
    (∫ z, P z.1 * J.logFlux F G z ∂J.law) + (∫ z, P z.1 * J.costFlux F G z ∂J.law) =
      ∫ z, P z.1 * J.excessFlux F G z ∂J.law := by
  rw [← integral_add (hp.integrable h.logarithm) (hp.integrable h.cost),← sub_eq_zero,
    ← integral_sub ((hp.integrable h.logarithm).add'' (hp.integrable h.cost))
      (hp.integrable h.excess)]
  apply J.antisymmetric
  intro z
  have hi : P (J.flip z).1 = P z.1 := hp.invariant z
  simp only [hi,← mul_add,← mul_sub,J.entropy_algebra F hg,target_flip]
  change P z.1 * (G (J.target z) * likelihood F G z.1 - G z.1 * likelihood F G (J.target z)) = _
  ring

theorem flip_mono {H U : α × Direction → ℝ} (hj : Integrable H J.law)
    (hk : Integrable U J.law)
    (h : ∀ᵐ z ∂J.law, H z + H (J.flip z) ≤ U z + U (J.flip z)) :
    (∫ z, H z ∂J.law) ≤ ∫ z, U z ∂J.law := by
  have h₁ : Integrable (fun z => H (J.flip z)) J.law :=
    J.balanced.integrable_comp_of_integrable hj
  have h₂ : Integrable (fun z => U (J.flip z)) J.law :=
    J.balanced.integrable_comp_of_integrable hk
  have hm := integral_mono_ae (hj.add'' h₁) (hk.add'' h₂) h
  rw [integral_add hj h₁,integral_add hk h₂,J.balanced.integral_comp' H,
    J.balanced.integral_comp' U] at hm
  linarith only [hm]

theorem Mask.log_le (hp : Mask J P) (h : J.FiniteTerms F G) (hf : ∀ᵐ a ∂μ, 0 ≤ F a)
    (hg : ∀ a, 0 < G a) (hi : Integrable (J.squareFlux F G) J.law) :
    (∫ z, P z.1 * J.logFlux F G z ∂J.law) ≤ ∫ z, P z.1 * J.squareFlux F G z ∂J.law := by
  let H := fun z : α × Direction => P z.1 * J.logFlux F G z
  let U := fun z : α × Direction => P z.1 * J.squareFlux F G z
  have hj : Integrable H J.law := hp.integrable h.logarithm
  have hk : Integrable U J.law := hp.integrable hi
  refine flip_mono hj hk ?_
  filter_upwards [J.ae_first hf,J.ae_target hf,h.support,
    J.balanced.quasiMeasurePreserving.ae h.support] with z hx hy hs hs'
  have ht : 0 < F (J.target z) → 0 < F z.1 := by
    intro hz
    simpa only [J.target_flip] using hs' hz
  have he : P (J.flip z).1 = P z.1 := hp.invariant z
  change H z + H (J.flip z) ≤ U z + U (J.flip z)
  simp only [H,U,he,← mul_add]
  exact mul_le_mul_of_nonneg_left (J.paired_flux F hg z hx hy ⟨hs,ht⟩) (hp.range z.1).1
theorem Mask.dissipation (hp : Mask J P) (h : J.FiniteTerms F G) (hf : ∀ᵐ a ∂μ, 0 ≤ F a)
    (hg : ∀ a, 0 < G a) (hi : Integrable (J.squareFlux F G) J.law) :
    (∫ z, P z.1 * J.excessFlux F G z ∂J.law) - (∫ z, P z.1 * J.costFlux F G z ∂J.law) ≤
      ∫ z, P z.1 * J.squareFlux F G z ∂J.law := by
  rw [← hp.balance h hg,add_sub_cancel_right]
  exact hp.log_le h hf hg hi

theorem Mask.full_cost (hp : Mask J P) (h : J.FiniteTerms F G) (hf : ∀ᵐ a ∂μ, 0 ≤ F a)
    (hg : ∀ a, 0 < G a) (hi : Integrable (J.squareFlux F G) J.law) :
    (∫ z, P z.1 * J.excessFlux F G z ∂J.law) - (∫ z, J.costFlux F G z ∂J.law) ≤
      ∫ z, P z.1 * J.squareFlux F G z ∂J.law := by
  refine le_trans (sub_le_sub_left ?_ _) (hp.dissipation h hf hg hi)
  refine integral_mono_ae (hp.integrable h.cost) h.cost ?_
  filter_upwards [h.pointwise hf hg] with z hz
  exact mul_le_of_le_one_left hz.1 (hp.range z.1).2

end Jump

end FengWangKac.Boltzmann
