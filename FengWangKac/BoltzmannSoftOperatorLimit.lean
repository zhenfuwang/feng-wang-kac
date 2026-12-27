import FengWangKac.BoltzmannLocalMoments

/-! # Continuity of reflected collision averages under dominated changes of rate -/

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

theorem softQ_cutoff (hb : b.Cutoff) (hf : PositiveDensity f) (hc : Continuous f)
    (γ : ℝ) (v : Velocity) : softQ b γ f v = Q (full b γ) f f v := by
  rw [softQ,← projection_product hf]
  congr 1
  unfold angularProjection projection
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hi : Integrable (fun σ => full b γ ((v,w),σ)) surface := by
    by_cases he : speed (v,w) = 0
    · simp [full,isotropic,he]
    simp_rw [full_eq he]
    exact (hb.integrable (incoming (v,w))).const_mul _
  exact congrArg (· * f w) (angularExcess_eq hf hc (full_axial b γ) hi)

variable {W : ℕ → Rate}

theorem RegularSlice.angular_limit (h : RegularSlice f a m L) (hb : b.Folded)
    (hw : ∀ n z, W n z ≤ full b γ z)
    (hl : ∀ z, Tendsto (fun n => W n z) atTop (𝓝 (full b γ z))) (p : Pair) :
    Tendsto (fun n => angularExcess (W n) f p) atTop (𝓝 (angularExcess (full b γ) f p)) := by
  unfold angularExcess
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence _
    (fun n => (h.gain_integrable hb (hw n) p).aestronglyMeasurable)
    (h.gain_integrable (γ := γ) hb (fun _ => le_rfl) p).norm ?_ ?_)
  · intro n
    filter_upwards with σ
    rw [norm_mul,norm_mul,Real.norm_of_nonneg ((W n).nonneg _),
      Real.norm_of_nonneg ((full b γ).nonneg _)]
    exact mul_le_mul_of_nonneg_right (hw n _) (norm_nonneg _)
  exact ae_of_all _ fun σ => (hl (p,σ)).mul_const _

theorem RegularSlice.projection_limit (h : RegularSlice f a m L) (hb : b.Folded)
    (hγ : VerySoft γ) (hw : ∀ n z, W n z ≤ full b γ z)
    (hl : ∀ z, Tendsto (fun n => W n z) atTop (𝓝 (full b γ z))) (v : Velocity) :
    Tendsto (fun n => angularProjection (W n) f v) atTop
      (𝓝 (angularProjection (full b γ) f v)) := by
  have hi := (velocityLaw_integrable h.density).mp
    (h.radial_bound hγ.1.le (hγ.2.trans (by norm_num)) v).integrable
  have hm (n) : Measurable (fun w => angularExcess (W n) f (v,w) * f w) :=
    ((measurable_angularExcess h.continuous.measurable _).comp
      (measurable_const.prodMk measurable_id)).mul h.continuous.measurable
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (hm n).aestronglyMeasurable) (hi.const_mul (softScale m L*b.betaTwo)) ?_ ?_
  · intro n
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (h.density.pos w),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.excess_abs hb (hw n) (v,w)) (h.density.pos w).le
  exact ae_of_all _ fun w => (h.angular_limit hb hw hl (v,w)).mul_const _

end FengWangKac.Boltzmann
