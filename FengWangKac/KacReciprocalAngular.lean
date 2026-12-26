import FengWangKac.KacReciprocalBounds
import FengWangKac.KacAngularEstimateBasic

/-! # Angular derivative of the weighted reciprocal test -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.KacReciprocal

variable {N : ℕ} {u : Configuration N → ℝ} {ψ : ℝ → ℝ}

theorem slope_derivative {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt reciprocalSlope (2 * (1+x)⁻¹ ^ 3) x := by
  have hd := ((((hasDerivAt_id' x).const_add (1 : ℝ)).inv
    (by positivity : 1+x ≠ 0)).pow 2).neg
  convert hd using 1
  norm_num
  field_simp

theorem slope_smooth (hu : ContDiff ℝ ∞ u) (hp : ∀ V, 0 ≤ u V) :
    ContDiff ℝ ∞ (fun V => reciprocalSlope (u V)) :=
  (((contDiff_const.add hu).inv (fun V => (add_pos_of_pos_of_nonneg zero_lt_one
    (hp V)).ne')).pow 2).neg

def test (χ u : Configuration N → ℝ) : Configuration N → ℝ :=
  χ * (fun V => reciprocalSlope (u V))

theorem test_smooth {χ : Configuration N → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ V, 0 ≤ u V) : ContDiff ℝ ∞ (test χ u) :=
  hc.mul (slope_smooth hu hp)

theorem test_support (χ u : Configuration N → ℝ) :
    tsupport (test χ u) ⊆ tsupport χ :=
  tsupport_mul_subset_left (f := χ) (g := fun V => reciprocalSlope (u V))

theorem angular_test (hc : ContDiff ℝ ∞ ψ) (hu : ContDiff ℝ ∞ u) (hp : ∀ V, 0 ≤ u V)
    (m : ℕ) (i j : Fin N) (k : Fin 3) (V : Configuration N) :
    angular (test (localEntropyWeight ψ m) u) i j k V =
      ψ (energy V) * (diagonalCutoff m V ^ 2 * (2 * (1+u V)⁻¹ ^ 3 * angular u i j k V) +
        2 * diagonalCutoff m V * (reciprocalSlope (u V)) * angular (diagonalCutoff m) i j k V) := by
  have hψ := hc.differentiable (by simp)
  have hw := hψ.comp ((contDiff_energy (N := N)).differentiable (by simp))
  have hz := (diagonalCutoff_smooth (N := N) m).differentiable (by simp)
  have hl := (slope_smooth hu hp).differentiable (by simp)
  have he : angular (ψ ∘ energy) i j k V = 0 :=
    angular_radial_zero (r := fun X => 2 * deriv ψ (energy X))
      (particleGradient_comp_energy hψ) i j k V
  have hx := hu.differentiable (by simp) V
  have hchain : angular (fun W => reciprocalSlope (u W)) i j k V =
      2 * (1+u V)⁻¹ ^ 3 * angular u i j k V := by
    rw [angular_eq_fderiv (hl V),angular_eq_fderiv hx]
    change fderiv ℝ (reciprocalSlope ∘ u) V _ = _
    rw [((slope_derivative (hp V)).comp_hasFDerivAt V hx.hasFDerivAt).fderiv]
    rfl
  rw [test,angular_mul ((localEntropyWeight_smooth hc m).differentiable (by simp) V)
    (hl V),hchain,localEntropyWeight,sq,angular_mul (hw V) ((hz.mul hz) V),
    angular_mul (hz V) (hz V),he]
  simp only [Pi.mul_apply,Function.comp_apply]
  ring

end FengWangKac.KacReciprocal
