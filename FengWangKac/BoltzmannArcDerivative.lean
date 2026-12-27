import FengWangKac.BoltzmannCubic
import FengWangKac.BoltzmannAngularYoung

/-! # The mixed second derivative along the collision arc -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}

def jetArc (h : Velocity → ℝ) (v : Velocity) (x : Spin) (s : ℝ) :=
  jetGap h v (v + kick s x)

def distanceArc (h : Velocity → ℝ) (v : Velocity) (x : Spin) (s : ℝ) :=
  √(jetArc h v x s)

theorem Cubic.arc_continuous (hc : Cubic h m L) (v : Velocity) (x : Spin) :
    Continuous (jetArc h v x) :=
  (hc.gap_continuous v).comp (continuous_const.add (continuous_kick continuous_id continuous_const))

theorem Cubic.distance_continuous (hc : Cubic h m L) (v : Velocity) (x : Spin) :
    Continuous (distanceArc h v x) := (hc.arc_continuous v x).sqrt

theorem distanceArc_nonneg (h : Velocity → ℝ) (v : Velocity) (x : Spin) (s : ℝ) :
    0 ≤ distanceArc h v x s := Real.sqrt_nonneg _

theorem distanceArc_sq (h : Velocity → ℝ) (v : Velocity) (x : Spin) (s : ℝ) :
    distanceArc h v x s ^ 2 = jetArc h v x s := Real.sq_sqrt (jetGap_nonneg _ _ _)

def arcVariation (A : Velocity → ℝ) (v : Velocity) (x : Spin) (s : ℝ) :=
  (fderiv ℝ A (v+kick s x) - fderiv ℝ A v) ((2:ℝ)⁻¹ • spoke x (s+π/2))

theorem FirstBound.variation_continuous (hA : FirstBound A L) (v : Velocity) (x : Spin) :
    Continuous (arcVariation A v x) := by
  have hd := hA.regular.continuous_fderiv le_rfl
  unfold arcVariation
  fun_prop

theorem FirstBound.arc_derivative (hA : FirstBound A L) (v : Velocity) (x : Spin) (s : ℝ) :
    HasDerivAt (fun t => A (v+kick t x) - fderiv ℝ A v (kick t x))
      (arcVariation A v x s) s := by
  have hd := (hA.regular.differentiable le_rfl (v+kick s x)).hasFDerivAt
  exact (hd.comp_hasDerivAt s ((kick_derivative x s).const_add v)).sub
    ((fderiv ℝ A v).hasFDerivAt.comp_hasDerivAt s (kick_derivative x s))

theorem FirstBound.arc_remainder (hA : FirstBound A L) (v : Velocity) (x : Spin) (hs : 0 ≤ s) :
    A (v+kick s x) - A v - fderiv ℝ A v (kick s x) = arcIntegral (arcVariation A v x) s := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hA.arc_derivative v x t) ((hA.variation_continuous v x).intervalIntegrable 0 s)
  have h₀ : kick 0 x = 0 := by simp [kick]
  rw [intervalIntegral.integral_of_le hs,h₀,add_zero,map_zero,sub_zero] at he
  rw [arcIntegral,he]
  ring

theorem arcVariation_bound (h : Velocity → ℝ) (hi : I.length ≤ 2) (v : Velocity)
    (x : Spin) (s : ℝ) :
    |arcVariation (partialD I h) v x s| ≤ 3*|x.1| * distanceArc h v x s := by
  rw [arcVariation,← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (jetGap_gradient h hi _ _) (norm_nonneg _)).trans ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),spoke_norm]
  change 3 * distanceArc h v x s * _ ≤ _
  have ha := mul_nonneg (abs_nonneg x.1) (distanceArc_nonneg h v x s)
  linarith only [ha]

theorem Cubic.arc_bound (hc : Cubic h m L) (hi : I.length ≤ 2) (v : Velocity)
    (x : Spin) (hs : 0 ≤ s) :
    |partialD I h (v+kick s x) - partialD I h v - fderiv ℝ (partialD I h) v (kick s x)| ≤
      3*|x.1| * arcIntegral (distanceArc h v x) s := by
  have hr := hc.first_bound hi
  rw [hr.arc_remainder v x hs,arcIntegral,arcIntegral,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hr.variation_continuous v x).integrableOn_Icc.mono_set Ioc_subset_Icc_self).abs
    (((hc.distance_continuous v x).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
    (arcVariation_bound h hi v x))

end FengWangKac.Boltzmann
