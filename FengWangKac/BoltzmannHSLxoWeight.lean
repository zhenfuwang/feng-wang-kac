import FengWangKac.BoltzmannHSLxoApprox

/-! # First-order approximation after multiplication by a fixed smooth weight -/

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

variable {k : ℕ} {A : Coordinates H (Fin k → ℝ)}
open Continuation.Viscosity Continuation.Viscosity.Comparison
variable {F G : (Fin k → ℝ) → ℝ} {X : Cloud A Ω T C}
variable {y₀ z₀ c : Fin k → ℝ} {ψ : ℝ → ℝ}


theorem weighted_differential (hF : ContDiff ℝ 1 F) (j : Fin k)
    (x v : Fin k → ℝ) (hψ : HasDerivAt ψ u (x j)) :
    fderiv ℝ (fun y => F y * ψ (y j)) x v =
      F x * (u * v j) + ψ (x j) * fderiv ℝ F x v := by
  have hg : HasFDerivAt (fun y : Fin k → ℝ => ψ (y j))
      (u • ContinuousLinearMap.proj j) x :=
    hψ.comp_hasFDerivAt x ((ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt)
  have hh := (hF.differentiable le_rfl x).hasFDerivAt.mul hg
  exact DFunLike.congr_fun hh.fderiv v

theorem weighted_approx (hF : ContDiff ℝ 1 F) (j : Fin k) (hψ : ContDiff ℝ 1 ψ)
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x, ‖x‖ ≤ R →
      ‖F x * (Comparison.primitive (fun t => p.eval t) (x j) + ψ 0) - F x * ψ (x j)‖ ≤ ε ∧
      ∀ v, ‖fderiv ℝ (fun y => F y * (Comparison.primitive (fun t => p.eval t) (y j) + ψ 0)) x v -
        fderiv ℝ (fun y => F y * ψ (y j)) x v‖ ≤ ε*‖v‖ := by
  have hk := isCompact_closedBall (0:Fin k → ℝ) R
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn (hF.continuous_fderiv le_rfl).continuousOn
  let K := 1 + |M| + |L|
  have hK : 0 < K := by unfold K; positivity
  let d := ε/(K*(1+R))
  have hd : 0 < d := by unfold d; positivity
  have he : K*d + d*R*K = ε := by unfold d; field_simp
  obtain ⟨p,hp⟩ := scalar_approximation hψ hR hd
  let g x := Comparison.primitive (fun t => p.eval t) x + ψ 0
  have hg (x : ℝ) : HasDerivAt g (p.eval x) x := by
    have hh := intervalIntegral.integral_hasDerivAt_right
      (p.continuous.intervalIntegrable 0 x) (p.continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
      p.continuous.continuousAt
    exact hh.add_const _

  refine ⟨p,fun x hx => ?_⟩
  have hx' : x ∈ Metric.closedBall (0:Fin k → ℝ) R := by simpa using hx
  have hf : ‖F x‖ ≤ K := by unfold K; linarith [hM x hx',le_abs_self M,abs_nonneg L]
  have hf' : ‖fderiv ℝ F x‖ ≤ K :=
    by unfold K; linarith [hL x hx',le_abs_self L,abs_nonneg M]
  obtain ⟨hu,hv⟩ := hp _ ((norm_le_pi_norm x j).trans hx)
  constructor
  · rw [← mul_sub,norm_mul]
    refine (mul_le_mul hf hu (norm_nonneg _) hK.le).trans ?_
    linarith [mul_nonneg hK.le hd.le]
  intro v
  rw [weighted_differential hF j x v (hg _),weighted_differential hF j x v
    (hψ.differentiable le_rfl _).hasDerivAt,add_sub_add_comm,← mul_sub,
    ← sub_mul,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  have hw := (ContinuousLinearMap.le_opNorm (fderiv ℝ F x) v).trans
    (mul_le_mul_of_nonneg_right hf' (norm_nonneg _))
  have hh := mul_le_mul hf (mul_le_mul hv (norm_le_pi_norm v j) (norm_nonneg _) hd.le)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK.le
  refine (add_le_add hh (mul_le_mul hu hw (norm_nonneg _) (mul_nonneg hd.le hR))).trans ?_
  rw [← he]
  ring_nf
  exact le_rfl

end Transport
end FengWangKac.Boltzmann
