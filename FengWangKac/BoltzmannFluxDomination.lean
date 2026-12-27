import FengWangKac.BoltzmannFluxDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # A common local integrable bound for the translated flux and its derivative -/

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

theorem FirstBound.direction (h : FirstBound A L) (i : Fin 3) :
    SupBound (D (basis i) A) L := by
  refine ⟨(h.regular.continuous_fderiv le_rfl).clm_apply continuous_const,fun v => ?_⟩
  simpa only [D,norm_basis,mul_one] using h.action v (basis i)

theorem partner_near (hv : ‖v-w‖ ≤ 1) (x : Spin) :
    ‖partner v x - partner w x‖ ≤ 1 := by
  rwa [partner,partner,sub_sub_sub_cancel_right]

theorem sampleFlux_near (hΛ : 0 ≤ Λ) (hA : SupBound A L) (hB : SupBound B L)
    (z : Spin × ℝ) (hv : |P (partner w z.1)| ≤ Λ*veil a (partner v z.1)) :
    |sampleFlux P A B z w| ≤ 2*Λ*L^2 * spinMajor a v z.1 := by
  have hp := hA.nonneg
  have hq := veil_pos a (partner v z.1)
  have ht (y r : Velocity) :
      |P (partner w z.1) * A y * B r| ≤ Λ*veil a (partner v z.1)*L*L := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hv (hA.bound _) (abs_nonneg _) (by positivity))
      (hB.bound _) (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans ((add_le_add (ht _ _) (ht _ _)).trans ?_)
  unfold spinMajor
  linarith only [mul_le_mul_of_nonneg_right (spinWeight_one z.1)
    (show 0 ≤ Λ*veil a (partner v z.1)*L^2 by positivity)]

theorem sampleFlux_derivative_bound (hP : FactorBounds P a Λ)
    (hA : FirstBound A L) (hB : FirstBound B L) (z : Spin × ℝ) (hv : ‖v-w‖ ≤ 1) :
    ‖fderiv ℝ (sampleFlux P A B z) w‖ ≤ 18*Λ*L^2 * spinMajor a v z.1 := by
  have hp := hP.value _ _ (partner_near hv z.1)
  have hd := hP.first _ _ (partner_near hv z.1)
  refine (first_basis_bound (C := 6*Λ*L^2 * spinMajor a v z.1) ?_).trans_eq (by ring)
  intro i
  have hi : |D (basis i) P (partner w z.1)| ≤ Λ*veil a (partner v z.1) := by
    have he := (fderiv ℝ P (partner w z.1)).le_opNorm (basis i)
    rw [norm_basis,mul_one,Real.norm_eq_abs] at he
    exact he.trans hd
  rw [direction_sampleFlux (hP.smooth.differentiable (by norm_num))
    (hA.regular.differentiable le_rfl) (hB.regular.differentiable le_rfl)]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    (sampleFlux_near hP.pos.le hA.toSupBound hB.toSupBound z hi)
    (sampleFlux_near hP.pos.le (hA.direction i) hB.toSupBound z hp)))
    (sampleFlux_near hP.pos.le hA.toSupBound (hB.direction i) z hp)).trans_eq ?_)
  ring

theorem sampleFlux_continuous (hP : Continuous P) (hA : Continuous A) (hB : Continuous B) :
    Continuous (Function.uncurry (sampleFlux P A B)) :=
  (flux_continuous hP hA hB).comp
    (continuous_snd.prodMk (continuous_swap.comp continuous_fst))

theorem param_derivative_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] {F : X → Velocity → ℝ}
    (h : Continuous (Function.uncurry F)) (v : Velocity) :
    Measurable (fun z => fderiv ℝ (F z) v) :=
  (measurable_fderiv_with_param ℝ h).comp (measurable_id.prodMk measurable_const)

theorem sampleFlux_derivative_measurable (hP : Continuous P)
    (hA : Continuous A) (hB : Continuous B) (v : Velocity) :
    Measurable (fun z => fderiv ℝ (sampleFlux P A B z) v) :=
  param_derivative_measurable (sampleFlux_continuous hP hA hB) v

end FengWangKac.Boltzmann
