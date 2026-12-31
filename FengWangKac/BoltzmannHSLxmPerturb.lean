import FengWangKac.BoltzmannHSLxmLinear

/-! # Passing to a zero perturbation of a smooth cylinder -/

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

theorem Cloud.Bounded.perturb (hX : X.Bounded R D)
    {U : ℝ → E → ℝ} (hs : ContDiff ℝ 1 (Function.uncurry U))
    (hg : ∀ t, 0 < t → X.Good (U t)) : X.Good (U 0) := by
  have he (t : ℝ) (y : E) : fderiv ℝ (U t) y =
      (fderiv ℝ (Function.uncurry U) (t,y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hd : HasFDerivAt (fun x : E => (t,x)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
      (hasFDerivAt_const t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
    exact ((hs.differentiable le_rfl (t,y)).hasFDerivAt.comp _ hd).fderiv
  have hr : ContDiff ℝ 1 (U 0) := hs.comp (contDiff_const.prodMk contDiff_id)
  have hc : Continuous (fun p : ℝ × E => fderiv ℝ (U p.1) p.2) := by
    simp_rw [he]
    exact (hs.continuous_fderiv le_rfl).clm_comp continuous_const
  refine hX.closed hr fun ε hε => ?_
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:E) R)
  have hh := hk.uniformContinuousOn_of_continuous
    (hs.continuous.prodMk hc).continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hh ε hε
  let t := min 1 (δ/2)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨_,hg t ht,fun y hy => ?_⟩
  have hy' : y ∈ Metric.closedBall (0:E) R := by simpa [Metric.mem_closedBall] using hy
  have hb := hu (t,y) ⟨⟨ht.le,min_le_left _ _⟩,hy'⟩ (0,y)
    ⟨⟨le_rfl,zero_le_one⟩,hy'⟩ (by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_pos ht,max_eq_left ht.le]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
  rw [Prod.dist_eq,max_lt_iff] at hb
  simp only [dist_eq_norm,Function.uncurry] at hb
  exact ⟨hb.1.le,fun v => (ContinuousLinearMap.le_opNorm
    (fderiv ℝ (U t) y - fderiv ℝ (U 0) y) v).trans
    (mul_le_mul_of_nonneg_right hb.2.le (norm_nonneg _))⟩

end Transport
end FengWangKac.Boltzmann
