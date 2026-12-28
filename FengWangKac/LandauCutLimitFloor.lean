import FengWangKac.LandauCutLimitSpatial

/-! # Removing the cutoff error in the Gaussian lower barrier -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

namespace Extraction
open Family
variable (Z : Extraction a B T f)

theorem floor (ht : t ∈ Icc 0 Z.τ) (x : Velocity) :
    gaussianBarrier (lowerMass a) (4*a.L₁) (dampingRate (4*a.L₁) Z.L) t x ≤ Z.u t x := by
  have ha : 0 < 4*a.L₁ := mul_pos (by norm_num) a.gradient_pos
  let k := dampingRate (4*a.L₁) Z.L
  have h₁ : Tendsto (fun n => gaussianBarrier (lowerMass a) (4*a.L₁) k (Z.family.clock n t) x)
      atTop (𝓝 (gaussianBarrier (lowerMass a) (4*a.L₁) k t x)) := by
    have hc : Continuous (fun t => gaussianBarrier (lowerMass a) (4*a.L₁) k t x) := by
      unfold gaussianBarrier
      fun_prop
    exact (hc.tendsto t).comp (Z.clock_limit ht)
  have h₂ := (Real.tendsto_exp_atBot.comp
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Z.family.grows).const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha))).const_mul (lowerMass a)
  rw [mul_zero] at h₂
  apply sub_nonpos.mp
  refine le_of_tendsto_of_tendsto (h₁.sub (Z.values t x)) h₂ (Eventually.of_forall fun n => ?_)
  exact (Z.family.solves n).lower Z.uniform.trace_pos (Z.uniform.trace n)
    (lowerMass_pos a) ha (initial_lower Z.family.density _) (Z.family.clock_mem n t) x

theorem pos (ht : t ∈ Icc 0 Z.τ) (x : Velocity) : 0 < Z.u t x :=
  (gaussianBarrier_pos (lowerMass_pos a) _ _ _ _).trans_le (Z.floor ht x)

theorem lower (ht : t ∈ Icc 0 Z.τ) (x : Velocity) :
    lowerMass a * exp (-(dampingRate (4*a.L₁) Z.L)*T) * exp (-(4*a.L₁)*‖x‖^2) ≤ Z.u t x := by
  refine le_trans ?_ (Z.floor ht x)
  rw [gaussianBarrier,mul_assoc,← exp_add]
  have h := a.gradient_pos
  have hl := Z.uniform.trace_pos
  have hk : 0 < dampingRate (4*a.L₁) Z.L := by unfold dampingRate; positivity
  have hh := mul_le_mul_of_nonneg_left (ht.2.trans Z.horizon.2) hk.le
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hh])) (lowerMass_pos a).le

end Extraction

end Cut

end Landau

end FengWangKac
