import FengWangKac.KacFisherPropagationResolvent
import FengWangKac.RotationAngularTest

/-!
# Weighted conservation and the quadratic perspective

The implicit angular step preserves every radial average. For a
second observable acted on by the same step, the perspective u²/g
decreases in radial average. Applied to derivatives in a nonrotating
coordinate this controls the rest of the Fisher information.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation
open Rotation Rotation.Solid

variable {s h : ℝ} {ρ g u Y : Velocity → ℝ}

theorem rate_weight (hw : Weight ρ) (hs : 0 < s) : Weight (fun x => ρ x * rate s x) :=
  hw.mul (rate_smooth hs) (rate_nonneg hs) (rate_even s) (rate_tangent hs)

theorem avg_lap (hw : Weight ρ) (hg : ContDiff ℝ ∞ g) : avg ρ (lap g) = 0 := by
  have hi (i : Fin 3) := hw.int_mul (X_smooth i (X_smooth i hg)).continuous
  simp only [avg,lap,mul_sum]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  exact sum_eq_zero fun i _ => hw.avg_X i (X_smooth i hg)

theorem avg_resolvent (hw : Weight ρ) (hs : 0 < s) (hg : ContDiff ℝ ∞ g) (h : ℝ) :
    avg ρ (resolvent s h g) = avg ρ g := by
  have hi := (rate_weight hw hs).int_mul (lap_smooth hg).continuous
  have he : (fun x => ρ x * resolvent s h g x) =
      fun x => ρ x * g x - h * (ρ x * rate s x * lap g x) :=
    funext fun x => by unfold resolvent; ring
  unfold avg
  rw [he,integral_sub (hw.int_mul hg.continuous) (hi.const_mul _),integral_const_mul]
  exact sub_eq_self.mpr (mul_eq_zero_of_right _ (avg_lap (rate_weight hw hs) hg))

private theorem cell (hg : ContDiff ℝ ∞ g) (hy : ContDiff ℝ ∞ Y) (i : Fin 3) (x : Velocity) :
    X i (X i (fun y => g y * Y y * Y y)) x =
      2 * Y x * X i (X i (fun y => g y * Y y)) x - Y x ^ 2 * X i (X i g) x +
        2 * g x * (X i Y x)^2 := by
  let p := fun y => g y * Y y
  have hp : ContDiff ℝ ∞ p := hg.mul hy
  change X i (X i (fun y => p y * Y y)) x = 2 * Y x * X i (X i p) x - _ + _
  rw [show X i (fun y => p y * Y y) = _ from funext (X_mul i hp hy),
    X_plus i ((X_smooth i hp).mul hy) (hp.mul (X_smooth i hy))]
  dsimp only
  rw [X_mul i (X_smooth i hp) hy,X_mul i hp (X_smooth i hy)]
  unfold p
  rw [show X i (fun y => g y * Y y) = _ from funext (X_mul i hg hy),
    X_plus i ((X_smooth i hg).mul hy) (hg.mul (X_smooth i hy))]
  dsimp only
  rw [X_mul i (X_smooth i hg) hy,X_mul i hg (X_smooth i hy)]
  ring

theorem perspective_step (hs : 0 < s) (hh : 0 ≤ h) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ x, 0 < resolvent s h g x) (hy : ContDiff ℝ ∞ Y) (x : Velocity) :
    resolvent s h (fun y => g y * Y y * Y y) x ≤
      resolvent s h (fun y => g y * Y y) x ^ 2 / resolvent s h g x := by
  have he : lap (fun y => g y * Y y * Y y) x =
      2 * Y x * lap (fun y => g y * Y y) x - Y x ^ 2 * lap g x +
        2 * g x * ∑ i, (X i Y x)^2 := by
    simp only [lap,cell hg hy,sum_add_distrib,sum_sub_distrib,← mul_sum]
  have hb : resolvent s h (fun y => g y * Y y * Y y) x ≤
      2 * Y x * resolvent s h (fun y => g y * Y y) x - Y x ^ 2 * resolvent s h g x := by
    unfold resolvent
    rw [he]
    have hn : 0 ≤ ∑ i, (X i Y x)^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hh (rate_nonneg hs x))
      (resolvent_positive hs hh hg hp x).le) hn]
  refine hb.trans ((le_div_iff₀ (hp x)).mpr ?_)
  linarith only [sq_nonneg (resolvent s h (fun y => g y * Y y) x - Y x * resolvent s h g x)]

theorem perspective_contraction (hw : Weight ρ) (hs : 0 < s) (hh : 0 ≤ h)
    (hg : ContDiff ℝ ∞ g) (hp : ∀ x, 0 < resolvent s h g x) (hu : ContDiff ℝ ∞ u) :
    avg ρ (fun x => u x ^ 2 / g x) ≤
      avg ρ (fun x => resolvent s h u x ^ 2 / resolvent s h g x) := by
  have hg' := resolvent_positive hs hh hg hp
  let Y := fun x => u x / g x
  have hy : ContDiff ℝ ∞ Y := hu.div hg (fun x => (hg' x).ne')
  have he : (fun x => g x * Y x) = u := funext fun x => mul_div_cancel₀ _ (hg' x).ne'
  have he' : (fun x => g x * Y x * Y x) = fun x => u x ^ 2 / g x := by
    funext x
    rw [congrFun he x]
    simp [Y,sq,mul_div_assoc]
  have hm := (hg.mul hy).mul hy
  rw [← he',← avg_resolvent hw hs hm h]
  have hi := hw.int_mul (resolvent_smooth (h := h) hs hm).continuous
  have hj := hw.int_mul (((resolvent_smooth (h := h) hs hu).continuous.pow 2).div
    (resolvent_smooth hs hg).continuous (fun x => (hp x).ne'))
  refine integral_mono hi hj fun x => mul_le_mul_of_nonneg_left ?_ (hw.nonneg x)
  have hb := perspective_step hs hh hg hp hy x
  rw [he] at hb
  exact hb

end FengWangKac.KacFisherPropagation
