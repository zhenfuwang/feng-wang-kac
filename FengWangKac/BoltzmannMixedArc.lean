import FengWangKac.BoltzmannArcAbsorption
import FengWangKac.BoltzmannMixedVariation

/-! # The mixed derivative estimate integrated over the scattering angle -/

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

def arcDissipation (a m : ℝ) (h : Velocity → ℝ) (v : Velocity) (x : Spin) (s : ℝ) :=
  m * thermal a 0 (partner v x) * jetArc h v x s

def mixedCost (b : Angular) (ν θ c C m Λ L δ : ℝ) :=
  (2+farCost θ)*Λ*(9*L)^2*b.betaTwo + 9*Λ*(9*L)^2/(δ*m) * ratioCost ν θ c C

theorem mixedCost_nonneg (h : PowerAngles b β ν θ c C) (hm : 0 < m) (hΛ : 0 ≤ Λ) (L : ℝ)
    (hδ : 0 < δ) : 0 ≤ mixedCost b ν θ c C m Λ L δ := by
  have := farCost_nonneg θ
  have := ratioCost_nonneg ν θ c h.upper_pos.le
  have := b.second_pos
  unfold mixedCost
  positivity

theorem arcCoefficient_square (hP : FactorBounds P a Λ) (hδ : 0 < δ) (hm : 0 < m)
    (L : ℝ) (v : Velocity) (x : Spin) :
    arcCoefficient P L v x ^ 2 / (δ * (m * thermal a 0 (partner v x))) ≤
      9*Λ*L^2/(δ*m)*spinMajor a v x := by
  have ht := (thermal_density hP.temperature 0).pos (partner v x)
  have he := hP.square (partner v x)
  have hb : x.1^2 ≤ spinWeight x := le_add_of_nonneg_left zero_le_one
  have hw := mul_le_mul he hb (sq_nonneg _) (by
    have := hP.pos
    have := veil_pos a (partner v x)
    positivity)
  unfold arcCoefficient spinMajor
  simp only [mul_pow,sq_abs]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg L)]

theorem Cubic.arc_integrable (hc : Cubic h m L) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (v : Velocity) (x : Spin) : Integrable (jetArc h v x) ρ := by
  refine (integrable_const ((wordsThrough 3).card * (2*L)^2)).mono' (hc.arc_continuous v x).aestronglyMeasurable ?_
  exact ae_of_all _ fun s => (Real.norm_of_nonneg (jetGap_nonneg h v (v+kick s x))).trans_le
    (hc.gap_bound _ _)

theorem mixedResidual_continuous (hP : Continuous P) (hA : Continuous A)
    (hB : Continuous B) (v : Velocity) :
    Continuous (fun z : Spin × ℝ => mixedResidual P A B v z.2 z.1) := by
  unfold mixedResidual motionLinear motion sideways spinTangent
  fun_prop

theorem PowerAngles.mixed_arc (hb : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hδ : 0 < δ) (hc : Cubic h m L) (hi : I.length ≤ 2)
    (hP : FactorBounds P a Λ) (hB : FirstBound B (9*L)) (v : Velocity) (x : Spin) :
    |∫ s, mixedResidual P (partialD I h) B v s x ∂regularAngles b ν θ ε| ≤
      mixedCost b ν θ c C m Λ L δ * spinMajor a v x +
        δ * (∫ s, arcDissipation a m h v x s ∂regularAngles b ν θ ε) := by
  haveI := hb.finite hε.1
  have hm := hc.floor_pos
  have ht := (thermal_density hP.temperature 0).pos (partner v x)
  have hl := hc.pos
  have hp := hP.pos
  have hx := spinMajor_nonneg a v x
  have hm' := mixedResidual_continuous hP.smooth.continuous
    (hc.first_bound hi).continuous hB.continuous v
  have he := hb.absorb hε (show 0 < δ * (m * thermal a 0 (partner v x)) by positivity)
    (arcCoefficient_nonneg P (show 0 ≤ 9*L by positivity) v x)
    (show 0 ≤ Λ*(9*L)^2*spinMajor a v x by positivity)
    ((hc.distance_continuous v x).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun s _ => distanceArc_nonneg _ _ _ _) (hc.arc_integrable _ v x)
    (fun _ => jetGap_nonneg _ _ _) (fun s _ => (distanceArc_sq h v x s).le)
    (H := fun s => mixedResidual P (partialD I h) B v s x)
    (hm'.comp (continuous_const.prodMk continuous_id)).measurable
    (fun s hs => by
      have hr := mixedResidual_small hc hi ⟨hs.1,hs.2.trans hb.angle.2⟩ hP hB v x
      exact hr.trans_eq (by ring))
    (fun s hs => (mixedResidual_bound hs hP (hc.first_bound hi) hB.toSupBound v x).trans_eq
      (by ring))
  refine he.trans ?_
  unfold arcDissipation mixedCost
  rw [integral_const_mul]
  have hh := mul_le_mul_of_nonneg_right
    (arcCoefficient_square hP hδ hm (9*L) v x) (ratioCost_nonneg ν θ c hb.upper_pos.le)
  linarith only [hh]

end FengWangKac.Boltzmann
