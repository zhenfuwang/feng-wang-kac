import FengWangKac.BoltzmannTaylor
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Bounding two derivatives by finite differences -/

noncomputable section
open Real Set Filter
open scoped Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ℝ}

variable {G : E → ℝ}

theorem derivative_of_shift (h : Differentiable ℝ G) (x z : E) :
    HasFDerivAt (fun w => G (w+z)-G w) (fderiv ℝ G (x+z)-fderiv ℝ G x) x := by
  have he := (h (x+z)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const z)
  simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq,Pi.sub_def] using
    he.sub (h x).hasFDerivAt

theorem TestBound.of_differences (h : ContDiff ℝ 2 G) (hC : 0 ≤ C)
    (h₀ : ∀ x, ‖G x‖ ≤ C) (h₁ : ∀ x y, ‖G x-G y‖ ≤ C*‖x-y‖)
    (h₂ : ∀ x y z, ‖(G (x+z)-G x) - (G (y+z)-G y)‖ ≤ C*‖z‖*‖x-y‖) :
    TestBound G C := by
  refine ⟨hC,h,h₀,fun y => norm_fderiv_le_of_lip' ℝ hC (Eventually.of_forall
    (fun x => h₁ x y)),?_⟩
  intro y
  refine norm_fderiv_le_of_lip' ℝ hC (Eventually.of_forall fun x => ?_)
  have he := derivative_of_shift (h.differentiable (by norm_num)) y (x-y)
  rw [add_sub_cancel] at he
  rw [← he.fderiv]
  exact norm_fderiv_le_of_lip' ℝ (mul_nonneg hC (norm_nonneg _))
    (Eventually.of_forall fun w => h₂ w y (x-y))

end FengWangKac.Boltzmann
