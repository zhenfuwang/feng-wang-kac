import FengWangKac.BoltzmannHSUhMeasure
import FengWangKac.BoltzmannHessianProduction

/-! # The exact collision-law representation of curvature production -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open Appendix
open Appendix.Regularized Appendix.Regularized.Transport

variable {v w ξ η : Velocity} {f g : Velocity → ℝ}
variable {A B C D K L M R T a c p r t s δ ε ρ τ γ θ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {q q' : Pair} {x : Event} {i : Fin 3}
variable {E : Axes} {h : coeff} {ℓ : Covector} {e : Velocity → Axes} {k : Velocity → coeff}

theorem center_linear_integrable (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) (he : ∀ v, Orthonormal ℝ (e v))
    (hm : Measurable (centerEvent p e k f))
    (hi : Integrable (centerEvent p e k f) (full b γ).law) :
    Integrable (fun v => linear p (e v) (k v) (Appendix.Regularized.slope f v) v
      (Q (full b γ) f f)) := by
  have hg := (law_criterion _ _).mp hi
  refine (nested_int hi).congr ?_
  filter_upwards [hg.prod_right_ae] with v hv
  have hu := (impact_integrable b γ v (section_measurable hm v)).mpr hv
  have hd := impact_integral b γ v (section_measurable hm v)
  rw [integral_prod_symm _ hu] at hd
  exact (integral_prod _ hv).symm.trans (hd.symm.trans (linear_angle hf hb hc hγ p he k v))

/-- Any measurable choice of maximizers gives the required first-variation
bound with exactly the integral of its associated two-particle test. -/
theorem center_production (hp : 1 < p) (hp' : p ≤ 2) (hf : Datum f C a L)
    (hb : b.Folded) (hc : b.Cutoff) (hγ : VerySoft γ)
    (he : Measurable e) (hk : Measurable k)
    (hm : ∀ v, Maximizer p (curvature f v) (e v) (k v)) :
    Production b γ p f (∫ x, centerEvent p e k f x ∂(full b γ).law) := by
  have hw : Weight f _ C a _ := ⟨hf.slice.bounds,hf.smooth⟩
  have hE (v) := (hm v).ortho
  have hM := centerEvent_measurable hf p he hk
  have hI := centerEvent_integrable hp hp' hf hc hγ he hk hm
  refine ⟨_,⟨center_linear_integrable hf hb hc hγ hE hM hI,
    (linear_law hf hb hc hγ hE hM hI).le⟩,fun v => ⟨_,_,hm v,?_⟩⟩
  rw [hw.score]

theorem production_of_center {d : ℝ} (hp : 1 < p) (hp' : p ≤ 2) (hf : Datum f C a L)
    (hb : b.Folded) (hc : b.Cutoff) (hγ : VerySoft γ)
    (hu : ∀ (e : Velocity → Axes) (k : Velocity → coeff), Measurable e → Measurable k →
      (∀ v, Maximizer p (curvature f v) (e v) (k v)) →
      (∫ x, centerEvent p e k f x ∂(full b γ).law) ≤ d) :
    Production b γ p f d := by
  obtain ⟨e,k,he,hk,hm⟩ := measurable_maximizer hp (center_curvature_cont hf)
  obtain ⟨w,hw,hw'⟩ := center_production hp hp' hf hb hc hγ he hk hm
  exact ⟨w,⟨hw.integrable,hw.le.trans (hu e k he hk hm)⟩,hw'⟩

end Fisher.Hessian
end FengWangKac.Boltzmann
