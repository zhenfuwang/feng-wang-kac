import FengWangKac.KacParticleRow
import FengWangKac.KacProcessNoise

/-! # Single ordered pair coefficients and the Coulomb fourth power estimate -/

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

def pairEntry (r : Component N) (j : Fin N) (k : Fin 3) (V : Configuration N) : ℝ :=
  pairNoise N (V r.1 - V j) k r.2

theorem pairEntry_measurable (r : Component N) (j : Fin N) (k : Fin 3) :
    Measurable (pairEntry r j k) :=
  (PiLp.continuous_apply 2 _ r.2).measurable.comp ((noise_measurable N k).comp
    ((measurable_pi_apply r.1).sub (measurable_pi_apply j)))

theorem pairNoise_sq (hn : 0 < N) (z : Velocity) (k : Fin 3) :
    ‖pairNoise N z k‖^2 ≤ 4 * ‖z‖⁻¹ := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 2 / (N:ℝ) ≤ 2 := div_le_self (by norm_num) hN
  have hk : ‖sigma z (axis k)‖^2 ≤ 2 / ‖z‖ := by
    rw [← sigma_trace]
    exact Finset.single_le_sum (f := fun l => ‖sigma z (axis l)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  rw [pairNoise,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,scale_square]
  refine (mul_le_mul hp hk (sq_nonneg _) (by norm_num)).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

theorem pairEntry_fourth (hn : 0 < N) (r : Component N) (j : Fin N) (k : Fin 3)
    (V : Configuration N) : ‖pairEntry r j k V‖^4 ≤ 16 * cost (V r.1 - V j) := by
  have hb := (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le
    (pairNoise N (V r.1 - V j) k) r.2) 2).trans (pairNoise_sq hn _ _)
  rw [show 4 = 2 * 2 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hb 2).trans ?_
  rw [mul_pow,inv_pow,cost]
  linarith

end FengWangKac.KacProcess
