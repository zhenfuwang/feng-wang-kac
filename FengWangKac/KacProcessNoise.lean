import FengWangKac.KacProcessSingular

/-! # Drift and quadratic noise bounds for an antisymmetric pair -/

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

theorem injection_norm (i : Fin N) (z : Velocity) : ‖injectionAt i z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  by_cases he : j = i
  · subst j; simp [injectionAt]
  simp [injectionAt,he]

theorem increment_norm (i j : Fin N) (z : Velocity) : ‖increment i j z‖ ≤ 2 * ‖z‖ := by
  rw [increment,ContinuousLinearMap.sub_apply,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (injection_norm i z) (injection_norm j z))

theorem pair_drift (hn : 0 < N) (i j : Fin N) (z : Velocity) :
    ‖increment i j (pairDrift N z)‖ ≤ 8 * cost z := by
  refine (increment_norm i j _).trans ?_
  linarith only [drift_bound hn z]

theorem quadratic (hn : 0 < N) (z : Velocity) :
    (∑ k, ‖pairNoise N z k‖^2) ≤ 4 * cost z := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 2 / (N:ℝ) ≤ 2 := div_le_self (by norm_num) hN
  simp_rw [pairNoise,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,scale_square]
  rw [← Finset.mul_sum,sigma_trace]
  refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2 / ‖z‖)).trans ?_
  rw [div_eq_mul_inv]
  linarith only [inv_cost z]

theorem pair_quadratic (hn : 0 < N) (V : Configuration N) (i j : Fin N) :
    (∑ k, ‖column V i j k‖^2) ≤ 16 * cost (V i - V j) := by
  refine (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _)
    (increment_norm i j (pairNoise N (V i - V j) k)) 2).trans ?_
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  linarith only [quadratic hn (V i - V j)]

end FengWangKac.KacProcess
