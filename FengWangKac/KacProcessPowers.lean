import FengWangKac.KacProcessProduct

/-! # Quadratic, cubic and quartic generator identities -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

theorem covariation_power (hc : ContDiff ℝ ∞ φ) (n : ℕ) (V : Configuration N) :
    covariation (fun w => φ w ^ n) φ V =
      (n : ℝ) * φ V ^ (n-1) * covariation φ φ V := by
  simp only [covariation, fderiv_fun_pow n (hc.differentiable (by simp) V), nsmul_eq_mul,
    ContinuousLinearMap.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem generator_square (hc : ContDiff ℝ ∞ φ) (V : Configuration N) :
    generator (fun w => φ w ^ 2) V =
      2 * φ V * generator φ V + covariation φ φ V := by
  simp_rw [sq]
  rw [generator_mul hc hc]
  ring

theorem generator_cube (hc : ContDiff ℝ ∞ φ) (V : Configuration N) :
    generator (fun w => φ w ^ 3) V = 3 * φ V * generator (fun w => φ w ^ 2) V -
      3 * φ V ^ 2 * generator φ V := by
  rw [show (fun w => φ w ^ 3) = (fun w => φ w ^ 2 * φ w) by ext; rw [pow_succ],
    generator_mul (hc.pow 2) hc,covariation_power hc,generator_square hc]
  norm_num
  ring

theorem generator_fourth (hc : ContDiff ℝ ∞ φ) (V : Configuration N) :
    generator (fun w => φ w ^ 4) V = 6 * φ V ^ 2 * generator (fun w => φ w ^ 2) V -
      8 * φ V ^ 3 * generator φ V := by
  rw [show (fun w => φ w ^ 4) = (fun w => φ w ^ 3 * φ w) by ext; rw [pow_succ],
    generator_mul (hc.pow 3) hc,covariation_power hc,generator_cube hc,generator_square hc]
  norm_num
  ring

end FengWangKac.KacProcess
