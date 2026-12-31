import FengWangKac.BoltzmannHSLxmClosed

/-! # Linearity of the projected continuity equation in its test -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

open Continuation.Viscosity Continuation.Viscosity.Comparison
variable {F G : E → ℝ} {X : Cloud A Ω T C}

theorem Cloud.Good.add (hf : X.Good F) (hg : X.Good G) (hX : X.Bounded R D) :
    X.Good (fun y => F y + G y) := by
  have hd (t : ℝ) (ht : 0 ≤ t) :
      X.response (fun y => F y + G y) t = X.response F t + X.response G t := by
    unfold response
    simp only [fderiv_fun_add (hf.regular.differentiable le_rfl _)
      (hg.regular.differentiable le_rfl _),ContinuousLinearMap.add_apply]
    exact integral_add (hX.response_int ht hf.regular) (hX.response_int ht hg.regular)
  have ht (t : ℝ) (ht : 0 ≤ t) :
      X.test (fun y => F y + G y) t = X.test F t + X.test G t :=
    integral_add (hX.test_int ht hf.regular.continuous) (hX.test_int ht hg.regular.continuous)
  refine ⟨hf.regular.add hg.regular,fun t hs => ?_,
    (hf.evolves.continuous.add hg.evolves.continuous).congr hd⟩
  rw [hd t hs]
  exact ((hf.evolves.derivative t hs).add (hg.evolves.derivative t hs)).congr ht (ht _ hs)

theorem Cloud.Good.scale (hf : X.Good F) (a : ℝ) : X.Good (fun y => a*F y) := by
  have hd : X.response (fun y => a*F y) = fun t => a*X.response F t := by
    funext t
    unfold response
    have hh (y : E) : fderiv ℝ (fun y => a*F y) y = a • fderiv ℝ F y :=
      ((hf.regular.differentiable le_rfl y).hasFDerivAt.const_smul a).fderiv
    simp only [hh,
      ContinuousLinearMap.smul_apply,smul_eq_mul,integral_const_mul]
  have ht : X.test (fun y => a*F y) = fun t => a*X.test F t := by
    ext t
    exact integral_const_mul _ _
  refine ⟨contDiff_const.mul hf.regular,?_⟩
  constructor
  · intro t hs
    rw [hd,ht]
    exact (hf.evolves.derivative t hs).const_mul _
  rw [hd]
  exact continuousOn_const.mul hf.evolves.continuous

theorem Cloud.Good.sub (hf : X.Good F) (hg : X.Good G) (hX : X.Bounded R D) :
    X.Good (fun y => F y - G y) := by
  simpa only [neg_mul,one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1)) hX

end Transport
end FengWangKac.Boltzmann
