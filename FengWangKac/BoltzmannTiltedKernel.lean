import FengWangKac.BoltzmannProfileEquation

/-! # Realization of the grazing regularization by reversible angular kernels -/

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

def tilted (b : Angular) (θ : ℝ) (hν : 0 < ν) (hε : 0 < ε) : Angular where
  value q := b q * grazingTilt ν θ ε (arccos q)
  measurable := b.measurable.mul ((grazingTilt_measurable _ _ _).comp measurable_arccos)
  nonneg q := mul_nonneg (b.nonneg _) (grazingTilt_pos hε _ _ _).le
  positive := by
    let g (σ : Direction) := grazingTilt ν θ ε (arccos (dot pole σ))
    let F (σ : Direction) := secondWeight b (dot pole σ) * g σ
    have he (σ) : secondWeight (fun q => b q * grazingTilt ν θ ε (arccos q))
        (dot pole σ) = F σ := (mul_assoc _ _ _).symm
    simp_rw [he]
    have hp (σ) : 0 < g σ := grazingTilt_pos hε _ _ _
    have hn (σ) : 0 ≤ F σ := mul_nonneg (b.second_nonneg _ _) (hp σ).le
    have hi : Integrable F surface := by
      have hg : Measurable g := (grazingTilt_measurable _ _ _).comp
        (measurable_arccos.comp (measurable_dot _))
      refine (b.second_integrable pole).mono'
        ((b.second_integrable pole).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
      filter_upwards with σ
      rw [Real.norm_of_nonneg (hn σ)]
      exact mul_le_of_le_one_right (b.second_nonneg _ _) (grazingTilt_le hε hν _ _)
    refine (integral_nonneg hn).lt_of_ne fun hz => b.second_pos.ne' ?_
    have hx := (integral_eq_zero_iff_of_nonneg hn hi).mp hz.symm
    apply (integral_eq_zero_iff_of_nonneg (b.second_nonneg pole) (b.second_integrable pole)).mpr
    filter_upwards [hx] with σ hs
    exact (mul_eq_zero.mp hs).resolve_right (hp σ).ne'

theorem tilted_angles (b : Angular) (θ : ℝ) (hν : 0 < ν) (hε : 0 < ε) :
    angleMeasure (tilted b θ hν hε) = regularAngles b ν θ ε := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [angleMeasure_lintegral _ hF,regularAngles,lintegral_withDensity_eq_lintegral_mul _
    (grazingTilt_measurable _ _ _).ennreal_ofReal hF]
  simp only [Pi.mul_apply]
  rw [angleMeasure_lintegral b ((grazingTilt_measurable ν θ ε).ennreal_ofReal.mul hF)]
  refine lintegral_congr fun σ => ?_
  simp only [tilted,ENNReal.ofReal_mul (b.nonneg _),mul_assoc]

theorem cutoff_of_finite_angles (b : Angular) [IsFiniteMeasure (angleMeasure b)] :
    b.Cutoff := by
  refine ⟨(b.measurable.comp (measurable_dot pole)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun σ => b.nonneg (dot pole σ))).mpr ?_⟩
  have h := angleMeasure_lintegral b (F := fun _ => 1) measurable_const
  simp only [mul_one,lintegral_const,one_mul] at h
  rw [← h]
  exact measure_lt_top _ _

theorem PowerAngles.tilted_cutoff (hb : PowerAngles b β ν θ c C) (hε : 0 < ε) :
    (tilted b θ hb.exponent.1 hε).Cutoff := by
  haveI : IsFiniteMeasure (angleMeasure (tilted b θ hb.exponent.1 hε)) := by
    rw [tilted_angles]
    exact hb.finite hε
  exact cutoff_of_finite_angles _

end FengWangKac.Boltzmann
