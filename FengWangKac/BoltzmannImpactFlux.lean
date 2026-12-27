import FengWangKac.BoltzmannImpactChange

/-! # An absolute flux estimate and the Maxwellian conjugation of the cutoff operator -/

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

def impactFlux (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) (p : Impact) :=
  partnerRate b γ v p * impactChange f v p

theorem impactFlux_integrable (hb : b.Cutoff) (hγ : VerySoft γ) (hM : MaxwellBounds a Λ)
    (hh : SupBound h L) (v : Velocity) :
    Integrable (impactFlux b γ (dressed a h) v) (volume.prod surface) := by
  letI := hb.angleFinite
  apply (impact_integrable _ _ _ (measurable_impactChange
    (continuous_dressed a hh.continuous) v)).mp
  exact ((flux_integrable hγ hM.base hh hh v).const_mul _).congr (impactChange_ae _ _ _ v).symm

theorem impactFlux_integral (b : Angular) (γ a : ℝ) (hh : Continuous h) (v : Velocity) :
    (∫ p, impactFlux b γ (dressed a h) v p ∂volume.prod surface) =
      thermal a 0 v * regularCollision (angleMeasure b) γ a h v := by
  unfold impactFlux
  rw [← impact_integral b γ v (measurable_impactChange (continuous_dressed a hh) v),
    integral_congr_ae (impactChange_ae γ a h v),integral_const_mul]
  rfl

theorem regularCollision_Q (hb : b.Cutoff) (hγ : VerySoft γ) (hM : MaxwellBounds a Λ)
    (hh : SupBound h L) (v : Velocity) :
    thermal a 0 v * regularCollision (angleMeasure b) γ a h v =
      Q (full b γ) (dressed a h) (dressed a h) v := by
  rw [← impactFlux_integral b γ a hh.continuous v,integral_prod _
    (impactFlux_integrable hb hγ hM hh v),Q_eq]
  rfl

def impactCost (b : Angular) (γ a Λ L : ℝ) :=
  2*Λ*L^2 * ((angleMeasure b).real univ * veilCost a γ)

theorem impactFlux_norm (hb : b.Cutoff) (hγ : VerySoft γ) (hM : MaxwellBounds a Λ)
    (hh : SupBound h L) (v : Velocity) :
    (∫ p, ‖impactFlux b γ (dressed a h) v p‖ ∂volume.prod surface) ≤
      ‖thermal a 0 v‖ * impactCost b γ a Λ L := by
  letI := hb.angleFinite
  have hp := hM.base.pos
  have he := (spinMajor_expected_prod hγ hM.base.temperature v (angleMeasure b)).scale
    (show 0 ≤ 2*Λ*L^2 by positivity)
  have hm := measurable_impactChange (continuous_dressed a hh.continuous) v
  have hn (p) : 0 ≤ partnerRate b γ v p := (full b γ).nonneg _
  have ha := (impactChange_ae (ρ := angleMeasure b) γ a h v).fun_comp norm
  simp only [Function.comp_def] at ha
  simp only [impactFlux,norm_mul,Real.norm_of_nonneg (hn _)]
  rw [← impact_integral _ _ _ hm.norm,integral_congr_ae ha]
  simp only [norm_mul,integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((integral_mono
    (flux_integrable hγ hM.base hh hh v).norm he.integrable ?_).trans he.le) (norm_nonneg _)
  intro z
  simp only [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (flux_bound hM.base hh hh v z.2 z.1)

end FengWangKac.Boltzmann
