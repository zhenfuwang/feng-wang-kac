import FengWangKac.BoltzmannHSEwTesting

/-! # Differential estimates and test functions with sixth-order growth -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}

theorem weight_eq (v : Velocity) : weight v = linearEnergy v ^ 2 := rfl

theorem linear_derivative (v : Velocity) :
    HasFDerivAt linearEnergy ((2:ℝ) • innerSL ℝ v) v := by
  simpa only [two_smul] using ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add (1:ℝ))

theorem linear_norm (v : Velocity) : ‖fderiv ℝ linearEnergy v‖ = 2 * ‖v‖ := by
  rw [(linear_derivative v).fderiv,norm_smul,innerSL_apply_norm,Real.norm_of_nonneg zero_le_two]

theorem weight_derivative (v : Velocity) :
    HasFDerivAt weight ((2 * linearEnergy v) • fderiv ℝ linearEnergy v) v := by
  simpa only [Nat.reduceSub,pow_one,two_smul,two_mul]
    using ((linear_derivative v).differentiableAt.hasFDerivAt.pow 2)

theorem weight_diff : Differentiable ℝ weight := fun v => (weight_derivative v).differentiableAt

theorem weight_derivative_continuous : Continuous (fderiv ℝ weight) :=
  (show ContDiff ℝ 1 weight from (contDiff_const.add (contDiff_norm_sq ℝ)).pow 2).continuous_fderiv le_rfl

theorem weight_norm (v : Velocity) : ‖fderiv ℝ weight v‖ ≤ 4 * weight v := by
  have hp := linearEnergy_pos v
  have hl : ‖v‖ ≤ linearEnergy v := by
    unfold linearEnergy
    nlinarith only [sq_nonneg (‖v‖-1/2)]
  rw [(weight_derivative v).fderiv,norm_smul,linear_norm,
    Real.norm_of_nonneg (mul_pos zero_lt_two hp).le,weight_eq]
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

theorem weight_eval_measurable {φ : Velocity → Velocity} (hφ : Measurable φ) :
    Measurable (fun v => fderiv ℝ weight v (φ v)) :=
  ((continuous_fst.clm_apply continuous_snd) :
    Continuous (fun z : (Velocity →L[ℝ] ℝ) × Velocity => z.1 z.2)).measurable.comp
      (weight_derivative_continuous.measurable.prodMk hφ)

def sixth (v : Velocity) := weight v * linearEnergy v

theorem sixth_eq (v : Velocity) : sixth v = bracket v^6 := by
  rw [sixth,weight_eq,← pow_succ,show 6 = 2*3 by decide,pow_mul,bracket_sq]
  rfl

theorem sixth_pos (v : Velocity) : 0 < sixth v := mul_pos (weight_pos _) (linearEnergy_pos _)

theorem sixth_bell (ha : 0 < a) (C : ℝ) : Integrable (fun v => sixth v * bell C a v) := by
  simp_rw [sixth_eq]
  exact Continuation.power_bell 3 ha C

structure SixthTest (ψ : Velocity → ℝ) (K : ℝ) : Prop where
  measurable : Measurable ψ
  nonneg : 0 ≤ K
  bound : ∀ v, ‖ψ v‖ ≤ K * sixth v

theorem SixthTest.majorant {ψ : Velocity → ℝ} {z : ℝ} (h : SixthTest ψ K)
    (hz : ‖z‖ ≤ B) : ‖ψ v * z‖ ≤ K * (sixth v * B) := by
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul (h.bound _) hz (norm_nonneg _) (mul_nonneg h.nonneg (sixth_pos _).le)

theorem SixthTest.integrable {ψ : Velocity → ℝ} (h : SixthTest ψ K) (hg : Measurable g)
    (ha : 0 < a) (hb : ∀ v, ‖g v‖ ≤ bell C a v) :
    Integrable (fun v => ψ v * g v) :=
  ((sixth_bell ha C).const_mul K).mono' (h.measurable.mul hg).aestronglyMeasurable
    (ae_of_all _ fun v => h.majorant (hb v))

theorem weight_eval_bound {φ : Velocity → Velocity} (hm : Measurable φ) (hK : 0 ≤ K)
    (hb : ∀ v, ‖φ v‖ ≤ K * linearEnergy v) :
    SixthTest (fun v => fderiv ℝ weight v (φ v)) (4*K) := by
  refine ⟨weight_eval_measurable hm,by positivity,fun v => ?_⟩
  refine ((fderiv ℝ weight v).le_opNorm (φ v)).trans
    ((mul_le_mul (weight_norm _) (hb _) (norm_nonneg _) (mul_pos (by norm_num) (weight_pos v)).le).trans_eq ?_)
  unfold sixth
  ring

end FengWangKac.Boltzmann.Fisher.Weighted
