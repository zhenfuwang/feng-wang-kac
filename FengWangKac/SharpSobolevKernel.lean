import FengWangKac.SharpInitialData
import FengWangKac.BernsteinMixed
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Mollification of logarithms with weak derivatives

The derivative identities are tested against arbitrary compactly
supported smooth functions. No exceptional set is evaluated at a
chosen velocity.
-/

noncomputable section
open MeasureTheory Filter Real Metric Set
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.Sobolev
open Bernstein

variable {L J K B R : ℝ} {n : ℕ} {u f g k : Velocity → ℝ}
  {x y z p q : Velocity}
open ContinuousLinearMap
open scoped Convolution

def radius (n : ℕ) := 1 / ((n:ℝ)+1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
theorem radius_le (n : ℕ) : radius n ≤ 1 := by
  unfold radius
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (by simp) |>.trans_eq (by norm_num)

def bump (n : ℕ) : ContDiffBump (0 : Velocity) where
  rIn := radius n / 2
  rOut := radius n
  rIn_pos := half_pos (radius_pos n)
  rIn_lt_rOut := half_lt_self (radius_pos n)

def kernel (n : ℕ) : Velocity → ℝ := (bump n).normed volume

theorem regular (n : ℕ) : ContDiff ℝ ∞ (kernel n) := (bump n).contDiff_normed
theorem compact (n : ℕ) : HasCompactSupport (kernel n) := (bump n).hasCompactSupport_normed
theorem nonneg (n : ℕ) (x : Velocity) : 0 ≤ kernel n x := (bump n).nonneg_normed x

def shift (k : Velocity → ℝ) (x y : Velocity) := k (x-y)

theorem shift_support (n : ℕ) (x : Velocity) :
    Function.support (shift (kernel n) x) ⊆ closedBall x (radius n) := by
  intro y hy
  have h : x-y ∈ Function.support (kernel n) := hy
  rw [kernel,(bump n).support_normed_eq,mem_ball,dist_zero_right] at h
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact h.le

theorem shift_compact (n : ℕ) (x : Velocity) : HasCompactSupport (shift (kernel n) x) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (shift_support n x)

theorem shift_mass (n : ℕ) (x : Velocity) : (∫ y, shift (kernel n) x y) = 1 :=
  (integral_sub_left_eq_self (kernel n) volume x).trans (bump n).integral_normed

theorem shift_smooth (hk : ContDiff ℝ ∞ k) (x : Velocity) :
    ContDiff ℝ ∞ (shift k x) := hk.comp (contDiff_const.sub contDiff_id)

theorem shift_deriv (hk : ContDiff ℝ ∞ k) (x p : Velocity) :
    D p (shift k x) = -shift (D p k) x := by
  funext y
  have he := ((hk.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x))
  change fderiv ℝ (k ∘ (fun z => x - z)) y p = -fderiv ℝ k (x-y) p
  rw [he.fderiv]
  simp

def convolve (k u : Velocity → ℝ) (x : Velocity) := ∫ y, k (x-y) * u y

theorem convolve_eq (k u : Velocity → ℝ) : convolve k u = u ⋆[lsmul ℝ ℝ, volume] k := by
  funext x
  rw [convolution_lsmul]
  simp only [convolve,smul_eq_mul,mul_comm]

theorem convolve_smooth (hk : ContDiff ℝ ∞ k) (hs : HasCompactSupport k)
    (hu : Continuous u) : ContDiff ℝ ∞ (convolve k u) := by
  rw [convolve_eq]
  exact hs.contDiff_convolution_right _ hu.locallyIntegrable hk

theorem convolve_deriv (hk : ContDiff ℝ ∞ k) (hs : HasCompactSupport k)
    (hu : Continuous u) (p : Velocity) : D p (convolve k u) = convolve (D p k) u := by
  have hi := hu.locallyIntegrable (μ := volume)
  have hc : ContDiff ℝ 1 k := hk.of_le (by simp)
  funext x
  rw [D,convolve_eq,(hs.hasFDerivAt_convolution_right _ hi hc x).fderiv,
    convolution_precompR_apply _ hi (hs.fderiv ℝ) (hc.continuous_fderiv le_rfl)]
  exact congrFun (convolve_eq (D p k) u).symm x

theorem convolve_tendsto (hu : Continuous u) (x : Velocity) :
    Tendsto (fun n => convolve (kernel n) u x) atTop (𝓝 (u x)) := by
  have he (n : ℕ) : convolve (kernel n) u x = (kernel n ⋆[lsmul ℝ ℝ, volume] u) x :=
    by rw [convolution_lsmul_swap]; rfl
  simp_rw [he]
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    (φ := bump) tendsto_one_div_add_atTop_nhds_zero_nat hu x

end FengWangKac.Sharp.Sobolev
