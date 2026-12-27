import FengWangKac.BoltzmannFluxDomination

/-! # Differentiation under the velocity and angular integrals -/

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

open Metric

variable [IsFiniteMeasure ρ]

theorem trilinear_continuous (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : SupBound A L) (hB : SupBound B L) : Continuous (trilinear ρ γ P A B) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have hf := sampleFlux_continuous hP.smooth.continuous hA.continuous hB.continuous
  have hi := (spinMajor_expected_prod hγ hP.temperature v ρ).integrable.const_mul (2*Λ*L^2)
  refine continuousAt_of_dominated (F := fun w z => sampleFlux P A B z w)
    (Eventually.of_forall fun w => (flux_integrable hγ hP hA hB w).1) ?_ hi ?_
  · filter_upwards [ball_mem_nhds v zero_lt_one] with w hw
    have he : ‖v-w‖ ≤ 1 := by rw [norm_sub_rev,← dist_eq_norm]; exact (mem_ball.mp hw).le
    exact ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le
      (sampleFlux_near hP.pos.le hA hB z (hP.value _ _ (partner_near he z.1)))
  exact ae_of_all _ fun z => (hf.comp (continuous_const.prodMk continuous_id)).continuousAt

def sampleDerivative (P A B : Velocity → ℝ) (v : Velocity) (z : Spin × ℝ) :=
  fderiv ℝ (sampleFlux P A B z) v

theorem trilinear_derivative (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : FirstBound A L) (hB : FirstBound B L) (v : Velocity) :
    Integrable (sampleDerivative P A B v) ((spinLaw γ).prod ρ) ∧
    HasFDerivAt (trilinear ρ γ P A B)
      (∫ z, sampleDerivative P A B v z ∂(spinLaw γ).prod ρ) v := by
  have hm := (sampleFlux_derivative_measurable hP.smooth.continuous
    hA.continuous hB.continuous v).aestronglyMeasurable (μ := (spinLaw γ).prod ρ)
  have hi := (spinMajor_expected_prod hγ hP.temperature v ρ).integrable.const_mul (18*Λ*L^2)
  have hf (w) := flux_integrable (ρ := ρ) hγ hP hA.toSupBound hB.toSupBound w
  refine ⟨hi.mono' hm (ae_of_all _ fun z => sampleFlux_derivative_bound hP hA hB z
    (by simp : ‖v-v‖ ≤ 1)),?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun w z => sampleFlux P A B z w)
    (F' := sampleDerivative P A B) zero_lt_one (Eventually.of_forall fun w => (hf w).1)
    (hf v) hm ?_ hi ?_
  · filter_upwards with z w hw
    have he : ‖v-w‖ ≤ 1 := by rw [norm_sub_rev,← dist_eq_norm]; exact (mem_ball.mp hw).le
    exact sampleFlux_derivative_bound hP hA hB z he
  filter_upwards with z w _
  exact (sampleFlux_diff (hP.smooth.differentiable (by norm_num))
    (hA.regular.differentiable le_rfl) (hB.regular.differentiable le_rfl) z w).hasFDerivAt

private theorem integral_direction_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X → Velocity →L[ℝ] ℝ} {f g h : X → ℝ} (p : Velocity)
    (hd : Integrable G μ) (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (he : ∀ x, G x p = f x + g x + h x) :
    (∫ x, G x ∂μ) p = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + ∫ x, h x ∂μ := by
  rw [ContinuousLinearMap.integral_apply hd]
  simp only [he]
  rw [integral_add (f := fun x => f x + g x) (hf.add hg) hh,integral_add hf hg]

theorem trilinear_direction (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hA : FirstBound A L) (hB : FirstBound B L) (hi : FactorBounds (D (basis i) P) a Λ) :
    D (basis i) (trilinear ρ γ P A B) = fun v =>
      trilinear ρ γ (D (basis i) P) A B v +
      trilinear ρ γ P (D (basis i) A) B v +
      trilinear ρ γ P A (D (basis i) B) v := by
  funext v
  obtain ⟨hd,he⟩ := trilinear_derivative (ρ := ρ) hγ hP hA hB v
  have hm := flux_integrable (ρ := ρ) hγ hi hA.toSupBound hB.toSupBound v
  have ha := flux_integrable (ρ := ρ) hγ hP (hA.direction i) hB.toSupBound v
  have hb := flux_integrable (ρ := ρ) hγ hP hA.toSupBound (hB.direction i) v
  rw [D,he.fderiv]
  refine integral_direction_sum (basis i) hd hm ha hb fun z => ?_
  exact direction_sampleFlux (hP.smooth.differentiable (by norm_num))
    (hA.regular.differentiable le_rfl) (hB.regular.differentiable le_rfl) (basis i) z v

end FengWangKac.Boltzmann
