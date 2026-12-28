import FengWangKac.BoltzmannCoerciveJensen
import FengWangKac.BoltzmannCoerciveApproximation

/-! # Uniform local square and absolute bounds for the normalized logarithms -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

def localMass (c A R : ℝ) :=
  volume.real (closedBall (0:Velocity) R) + (gaussianFloor c A R)⁻¹

theorem localMass_pos (hc : 0 < c) (A R : ℝ) : 0 < localMass c A R :=
  add_pos_of_nonneg_of_pos measureReal_nonneg (inv_pos.mpr (mul_pos hc (exp_pos _)))

def localAbs (R : ℝ) (h : Velocity → ℝ) :=
  (closedBall (0:Velocity) R).indicator (fun v => |h v|)

theorem localAbs_nonneg (R : ℝ) (h : Velocity → ℝ) (v : Velocity) :
    0 ≤ localAbs R h v :=
  indicator_nonneg (fun _ _ => abs_nonneg _) _

namespace Trial
variable (d : Trial c C a A g f r)
include d

theorem local_sq (hv : ‖v‖ ≤ R) :
    signal r f g v ^ 2 ≤ (gaussianFloor c A R)⁻¹ * (r^2 * density f g v) := by
  rw [le_inv_mul_iff₀ (d.base.floor_pos _)]
  refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (d.signal_sq v)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) (neg_nonpos.mpr d.base.exponent.le))) d.base.lower_pos.le

theorem expected (R : ℝ) :
    Expected volume (localAbs R (signal r f g)) (localMass c A R) := by
  let S := closedBall (0:Velocity) R
  have hS : MeasurableSet S := measurableSet_closedBall
  have h₁ : Expected volume (S.indicator (fun _ => (1:ℝ))) (volume.real S) := by
    refine ⟨(integrable_indicator_iff hS).mpr
      (integrableOn_const measure_closedBall_lt_top.ne),?_⟩
    rw [integral_indicator_const _ hS,smul_eq_mul,mul_one]
  have h₂ : Expected volume (fun v => r^2 * density f g v) 1 :=
    ⟨d.entropy_int.const_mul _,by rw [integral_const_mul]; exact d.unit.le⟩
  have h₃ := h₂.scale (inv_pos.mpr (d.base.floor_pos R)).le
  rw [mul_one] at h₃
  refine (h₁.add h₃).mono (d.signal_meas.abs.indicator hS) (localAbs_nonneg _ _) (fun v => ?_)
  unfold localAbs
  by_cases hv : v ∈ S
  · rw [indicator_of_mem hv,indicator_of_mem hv]
    have hn : ‖v‖ ≤ R := by simpa [S,mem_closedBall] using hv
    linarith only [d.local_sq hn,sq_nonneg (|signal r f g v| - 1),sq_abs (signal r f g v),
      sq_nonneg (signal r f g v)]
  rw [indicator_of_notMem hv,indicator_of_notMem hv,zero_add]
  exact mul_nonneg (inv_pos.mpr (d.base.floor_pos _)).le
    (mul_nonneg (sq_nonneg _) (density_nonneg d.bounds d.base _))

end Trial

end HardRelaxation

end FengWangKac.Boltzmann
