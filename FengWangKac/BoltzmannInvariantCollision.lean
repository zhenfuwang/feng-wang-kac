import FengWangKac.BoltzmannInvariantFlux

/-! # Weighted integrability and conservation for each regularized collision -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

variable {φ : Velocity → ℝ}

theorem measurable_eventFlux (W : Rate) (hf : Continuous f) :
    Measurable (eventFlux W f) := by
  have hp : Continuous (product f f) := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  exact W.measurable.mul ((hp.comp continuous_outgoing).sub (hp.comp continuous_fst)).measurable

theorem weighted_impact (hb : b.Cutoff) (hγ : VerySoft γ) (hM : MaxwellBounds a Λ)
    (hh : SupBound h L) (hm : Measurable φ) (hi : Integrable (fun v => φ v * thermal a 0 v)) :
    Integrable (fun z : Velocity × Impact =>
      φ z.1 * impactFlux b γ (dressed a h) z.1 z.2) (volume.prod (volume.prod surface)) := by
  have hu : Measurable (fun z : Velocity × Impact =>
      φ z.1 * impactFlux b γ (dressed a h) z.1 z.2) :=
    (hm.comp measurable_fst).mul ((measurable_eventFlux (full b γ)
      (continuous_dressed a hh.continuous)).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
  refine (integrable_prod_iff hu.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun v => (impactFlux_integrable hb hγ hM hh v).const_mul (φ v)),?_⟩
  refine (hi.norm.mul_const (impactCost b γ a Λ L)).mono'
    hu.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [norm_mul,integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (impactFlux_norm hb hγ hM hh v) (norm_nonneg _)

theorem CollisionInvariant.regular (hφ : CollisionInvariant φ)
    (hb : b.Cutoff) (hγ : VerySoft γ) (hM : MaxwellBounds a Λ)
    (hh : SupBound h L) (hm : Measurable φ) (hi : Integrable (fun v => φ v * thermal a 0 v)) :
    Integrable (fun v => φ v * thermal a 0 v * regularCollision (angleMeasure b) γ a h v) ∧
      (∫ v, φ v * thermal a 0 v * regularCollision (angleMeasure b) γ a h v) = 0 := by
  let F (z : Event) := φ (before z).1 * eventFlux (full b γ) (dressed a h) z
  have hp := (measurePreserving_prodAssoc (volume : Measure Velocity)
    (volume : Measure Velocity) surface).symm
  have hi' := weighted_impact hb hγ hM hh hm hi
  have he : Integrable F events :=
    (hp.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mp hi'
  have hz : (∫ z : Velocity × Impact, φ z.1 * impactFlux b γ (dressed a h) z.1 z.2
      ∂volume.prod (volume.prod surface)) = 0 := (hp.integral_comp' F).trans (hφ.flux he)
  have ht := hi'.integral_prod_left
  rw [integral_prod _ hi'] at hz
  simp only [integral_const_mul,impactFlux_integral b γ a hh.continuous,← mul_assoc] at ht hz
  exact ⟨ht,hz⟩

end FengWangKac.Boltzmann
