import FengWangKac.KacFisherPropagationTangent
import FengWangKac.RotationAngularTest

/-!
# The angular generator dissipates localized Fisher information

The sign holds with any smooth compact invariant weight. No decay
of the input density or its derivatives is needed for this step.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.KacFisherPropagation
open Rotation Bernstein

variable {f ρ : Velocity → ℝ} {s : ℝ}

theorem rate_cost (hs : 0 < s) (Y : Velocity → ℝ) (x : Velocity) :
    39/40 * core s x * (angularEnergy Y x - 12/5 * Y x^2) ≤
      variationCost (rate s) Y x := by
  unfold variationCost rate
  rw [core_gradient hs,real_inner_smul_left]
  have he := mul_le_mul_of_nonneg_left (radial_square (slope_bound hs x) Y x) (core_pos hs x).le
  linarith only [he,mul_nonneg (mul_nonneg (core_pos hs x).le (sq_nonneg ‖x‖))
    (sq_nonneg ‖gradient Y x‖)]

theorem core_weight (hw : Weight ρ) (hs : 0 < s) : Weight (fun x => ρ x * core s x) := by
  apply hw.mul (core_smooth hs) (fun x => (core_pos hs x).le) (fun x => by simp [core])
  intro i x
  have hd : DifferentiableAt ℝ (fun t => (s+t)^(-5/2:ℝ)) (Solid.rad x) :=
    (differentiableAt_id.const_add s).rpow_const
      (Or.inl (show s + Solid.rad x ≠ 0 by unfold Solid.rad; positivity))
  have he := hd.hasFDerivAt.comp x (Solid.rad_smooth.differentiable (by simp) x).hasFDerivAt
  change X i ((fun t => (s+t)^(-5/2:ℝ)) ∘ Solid.rad) x = _
  rw [X,he.fderiv,ContinuousLinearMap.comp_apply,
    show fderiv ℝ Solid.rad x (rot i x) = 0 from Solid.X_rad i x,map_zero]

private theorem tangent_bound (hw : Weight ρ) (hs : 0 < s)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (i : Fin 3) :
    (∫ x, ρ x * tangent (logDensity f) (fun y => rate s y * X i (X i f) y) x) +
    2 * (39/40) * (∫ x, ρ x * core s x * (f x * (angularEnergy (X i (logDensity f)) x -
      12/5 * X i (logDensity f) x ^ 2))) ≤ 0 := by
  have hl : ContDiff ℝ ∞ (logDensity f) := hf.log fun x => (hp x).ne'
  let Y := X i (logDensity f)
  have hy : ContDiff ℝ ∞ Y := X_smooth i hl
  have ha : Continuous (angularEnergy Y) :=
    continuous_finset_sum _ fun j _ => (X_smooth j hy).continuous.pow 2
  have hi := hw.int_mul (tangent_smooth hl
    ((rate_smooth hs).mul (X_smooth i (X_smooth i hf)))).continuous
  have hj := (core_weight hw hs).int_mul (hf.continuous.mul
    (ha.sub ((continuous_const (y := (12/5:ℝ))).mul (hy.continuous.pow 2))))
  have hx := tangent_smooth hl ((rate_smooth hs).mul (X_smooth i hf))
  rw [← integral_const_mul,← integral_add hi (hj.const_mul _)]
  refine le_trans ?_ (hw.avg_X i hx).le
  refine integral_mono (hi.add (hj.const_mul _)) (hw.int_mul (X_smooth i hx).continuous) fun x => ?_
  rw [tangent_rotation (rate_smooth hs) (rate_tangent hs) hf hp]
  have h := mul_le_mul_of_nonneg_left (rate_cost hs Y x)
    (mul_nonneg (hw.nonneg x) (hp x).le)
  dsimp only [Y] at *
  linarith only [h]

theorem tangent_sum (L : Velocity → ℝ) {G : Fin 3 → Velocity → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (G i)) (x : Velocity) :
    tangent L (fun y => ∑ i, G i y) x = ∑ i, tangent L (G i) x := by
  have he : gradient (fun y => ∑ i, G i y) x = ∑ i, gradient (G i) x := by
    simp only [gradient,fderiv_fun_sum (fun i _ => (hg i).differentiable (by simp) x),map_sum]
  simp only [tangent,metric,he,inner_sum,mul_sum,sum_sub_distrib]

theorem tangent_integral_nonpos (hw : Weight ρ) (hs : 0 < s)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (he : ∀ x, f (-x) = f x) :
    avg ρ (tangent (logDensity f) (fun y => rate s y * lap f y)) ≤ 0 := by
  have hl : ContDiff ℝ ∞ (logDensity f) := hf.log fun x => (hp x).ne'
  have hg (i : Fin 3) := (rate_smooth hs).mul (X_smooth i (X_smooth i hf))
  have hi (i : Fin 3) := hw.int_mul (tangent_smooth hl (hg i)).continuous
  have hh := (core_weight hw hs).angular_remainder hf hp he
  have hn := sum_le_sum (s := univ) fun i _ => tangent_bound hw hs hf hp i
  rw [sum_add_distrib,← mul_sum,sum_const_zero] at hn
  simp only [avg,lap,mul_sum,tangent_sum _ hg]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  linarith only [hh,hn]

end FengWangKac.KacFisherPropagation
