import FengWangKac.SharpGhostMoment
import FengWangKac.SharpGeometrySubsample

/-!
# The inverse eigenvalue multiplier on the reserve group
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable {N k : ℕ} {l H : ℝ} {f : Velocity → ℝ}

def inverseCube (V : Configuration N) := (ell V ^ 3)⁻¹

def multiplier (V : Configuration N) := Real.sqrt (inverseCube V)

theorem inverseCube_nonneg (V : Configuration N) : 0 ≤ inverseCube V :=
  inv_nonneg.mpr (pow_nonneg (ell_nonneg V) _)

theorem measurable_inverseCube : Measurable (inverseCube : Configuration N → ℝ) :=
  (measurable_ell.pow_const 3).inv

theorem measurable_multiplier : Measurable (multiplier : Configuration N → ℝ) :=
  measurable_inverseCube.sqrt

theorem multiplier_square (V : Configuration N) : multiplier V ^ 2 = inverseCube V :=
  Real.sq_sqrt (inverseCube_nonneg _)

def multiplierCost (l H : ℝ) (r : ℕ) := ellCost l H (3*r) ^ (r:ℝ)⁻¹

theorem multiplier_moment (hl : 0 < l) (hH : 0 < H) (hr : 0 < r)
    (hk : 8*(3*(r:ℝ)+4) ≤ k) (hf : GaussianProfile l H f) :
    Moment (law (hf.toPositiveDensity.law : Measure Velocity) k) r
      (fun t => multiplier t ^ 2) (multiplierCost l H r) := by
  have he (V : Configuration k) : (multiplier V ^ 2)^r = ell V ^ (-(3*(r:ℝ))) := by
    rw [multiplier_square,inverseCube,inv_pow,Real.rpow_neg (ell_nonneg _),
      Real.rpow_mul (ell_nonneg _),Real.rpow_natCast,Real.rpow_ofNat]
  obtain ⟨_,hi,hb⟩ := ell_moment hl hH (show 0 < 3*(r:ℝ) by positivity) hk hf
  have hc := ellCost_pos l H (3*r)
  refine ⟨rpow_nonneg hc.le _,ae_of_all _ (fun _ => sq_nonneg _),
    (measurable_multiplier.pow_const _).aemeasurable,?_,?_⟩
  · simp_rw [he]
    exact hi
  simp_rw [he]
  rw [multiplierCost,← Real.rpow_natCast,Real.rpow_inv_rpow hc.le (by positivity)]
  exact hb

theorem inverseCube_reserve (hN : 0 < N) (hk : N ≤ 4*k)
    (σ : Fin k ↪ Fin N) (V : Configuration N) (hp : 0 < ell (V ∘ σ)) :
    inverseCube V ≤ 64 * multiplier (V ∘ σ)^2 := by
  have hc : (1:ℝ)/4 ≤ (k:ℝ)/N := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (N:ℝ) ≤ 4*k by exact_mod_cast hk]
  have h := (mul_le_mul_of_nonneg_right hc hp.le).trans (ell_lower V σ)
  rw [multiplier_square,inverseCube,inverseCube]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)/4 * ell (V ∘ σ)) h 3
  refine (inv_anti₀ (by positivity) he).trans_eq ?_
  rw [mul_pow,mul_inv]
  norm_num

end FengWangKac.Sharp.Ghost
