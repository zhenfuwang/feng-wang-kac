import FengWangKac.SharpBorelProjection
import FengWangKac.SharpRosenthalChange

/-! # The first-label projection has the integrated likelihood as density -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

variable [IsProbabilityMeasure μ] {R : Block E n → ℝ} {P : Measure (Block E n)}

theorem marginal_nonneg (hn : 0 ≤ᵐ[iid μ n] R) (hk : k ≤ n) :
    0 ≤ᵐ[iid μ k] marginal μ hk R := by
  have ha := (append_preserving μ hk).quasiMeasurePreserving.ae hn
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with x hx
  exact integral_nonneg_of_ae hx

theorem marginal_integrable (hi : Integrable R (iid μ n)) (hk : k ≤ n) :
    Integrable (marginal μ hk R) (iid μ k) :=
  ((append_preserving μ hk).integrable_comp_of_integrable hi).integral_prod_left

theorem project_eq (hn : 0 ≤ᵐ[iid μ n] R) (hi : Integrable R (iid μ n))
    (he : P = weighted (iid μ n) R) (hk : k ≤ n) :
    project hk P = weighted (iid μ k) (marginal μ hk R) := by
  rw [he]
  have h : MeasurePreserving (first hk) (weighted (iid μ n) R)
      (weighted (iid μ k) (marginal μ hk R)) := by
    apply weighted_map hi hn (marginal_integrable hi hk) (marginal_nonneg hn hk)
      (first_measurable hk)
    intro g hg
    have hp := (hg.comp (first_measurable hk)).integrable_mul hi
    have hh := append_preserving μ hk
    have hj := hh.integrable_comp_of_integrable hp
    have he' := integral_map hh.measurable.aemeasurable
      (hp.aestronglyMeasurable.mono_measure (le_of_eq hh.map_eq))
    rw [hh.map_eq] at he'
    refine he'.trans ((integral_prod _ hj).trans ?_)
    simp only [Function.comp_apply,first_append,integral_mul_const,marginal]
  exact h.map_eq

end FengWangKac.Sharp.Borel
