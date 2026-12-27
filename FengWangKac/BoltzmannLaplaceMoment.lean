import FengWangKac.BoltzmannThermalLaplace
import FengWangKac.BoltzmannExpected

/-! # Gaussian averaging of a subgaussian Laplace bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure (Configuration n)} {I : Finset (Fin n)}

open Sums

theorem average_expected {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {Q : Measure β} [SFinite P] [SFinite Q] {f : α → β → ℝ} {h : β → ℝ}
    (hm : Measurable (Function.uncurry f)) (hp : ∀ x y, 0 ≤ f x y)
    (hf : ∀ y, Expected P (fun x => f x y) (h y)) (hh : Expected Q h C) :
    Expected P (fun x => ∫ y, f x y ∂Q) C := by
  have hi : Integrable (Function.uncurry f) (P.prod Q) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun y => (hf y).integrable,?_⟩
    refine hh.integrable.mono'
      hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hp _ _)]
    exact (hf y).le
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  exact (integral_mono hi.integral_prod_right hh.integrable (fun y => (hf y).le)).trans hh.le

def LaplaceBound (μ : Measure Velocity) (B : ℝ) :=
  ∀ ξ : Velocity, Expected μ (fun v => exp ⟪v,ξ⟫_ℝ) (exp (B*‖ξ‖^2/2))

theorem gaussian_average (hs : 0 < s) (v : Velocity) :
    (∫ ξ, exp ⟪v,ξ⟫_ℝ ∂((thermal_density (by positivity : 0 < 2*s) 0).law :
      Measure Velocity)) = exp (s*‖v‖^2) := by
  simp_rw [real_inner_comm _ v]
  rw [thermal_laplace (by positivity : 0 < 2*s) 0 v,inner_zero_left,zero_add]
  congr 1
  ring

theorem thermal_quadratic (hs : 0 < s) (hb : 2*B*s < 1) :
    Expected ((thermal_density (by positivity : 0 < 2*s) 0).law : Measure Velocity)
      (fun ξ => exp (B*‖ξ‖^2/2)) (gaussianFactor B s) := by
  have hb' : 2*(2*s)*(B/2) < 1 := by linarith only [hb]
  have he := thermal_energy (by positivity : 0 < 2*s) hb'
  rw [show (fun v : Velocity => exp (B*‖v‖^2/2)) = fun v => exp (B/2*‖v‖^2) by
    funext v; congr 1; ring]
  rw [gaussianFactor,show 2*B*s = 2*(2*s)*(B/2) by ring]
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (gaussianFactor_pos hb').ne'),he.le⟩

theorem LaplaceBound.energy [SFinite μ] (h : LaplaceBound μ B)
    (hs : 0 < s) (hb : 2*B*s < 1) :
    Expected μ (fun v => exp (s*‖v‖^2)) (gaussianFactor B s) := by
  have he := average_expected (f := fun v ξ : Velocity => exp ⟪v,ξ⟫_ℝ)
    (by unfold Function.uncurry; fun_prop) (fun _ _ => (exp_pos _).le)
    h (thermal_quadratic hs hb)
  simpa only [gaussian_average hs] using he

end FengWangKac.Boltzmann
