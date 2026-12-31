import FengWangKac.BoltzmannHSLxnPolynomial

/-! # Uniform approximation of the value and derivative on symmetric intervals -/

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


theorem scalar_approximation (hs : ContDiff ℝ 1 ψ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x, ‖x‖ ≤ R →
      ‖Comparison.primitive (fun t => p.eval t) x + ψ 0 - ψ x‖ ≤ ε*R ∧
      ‖p.eval x - deriv ψ x‖ ≤ ε := by
  have hd := hs.continuous_deriv le_rfl
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-R) R (deriv ψ)
    hd.continuousOn ε hε
  have hb (x : ℝ) (hx : ‖x‖ ≤ R) : ‖p.eval x - deriv ψ x‖ ≤ ε := by
    rw [Real.norm_eq_abs] at hx ⊢
    exact (hp x (abs_le.mp hx)).le
  refine ⟨p,fun x hx => ⟨?_,hb x hx⟩⟩
  have he : ψ x - ψ 0 = ∫ r in (0:ℝ)..x, deriv ψ r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => (hs.differentiable le_rfl y).hasDerivAt) (hd.intervalIntegrable _ _)).symm
  rw [show Comparison.primitive (fun t => p.eval t) x + ψ 0 - ψ x =
      Comparison.primitive (fun t => p.eval t) x - (ψ x - ψ 0) by ring,
    he,Comparison.primitive,← intervalIntegral.integral_sub
      (p.continuous.intervalIntegrable _ _) (hd.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans ?_
  · intro y hy
    apply hb
    have hh : uIoc (0:ℝ) x ⊆ Icc (-R) R := by
      apply uIoc_subset_uIcc.trans
      exact uIcc_subset_Icc ⟨by linarith,hR⟩ (abs_le.mp (by simpa using hx))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (hh hy)
  simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hx hε.le

end Transport
end FengWangKac.Boltzmann
