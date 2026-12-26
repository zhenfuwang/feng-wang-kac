import FengWangKac.DissipationCutoffPair
import FengWangKac.LandauEntropy

/-!
# Gaussian cutoff for the Landau entropy dissipation

The inner region pays the factor (2R)³. The other factor of two in
the integrated estimate comes from the normalization of the Landau
dissipation. All constants in the tail estimate are fixed before the
choice of a classical solution or a time slice.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac
namespace DissipationCutoff

def tailConstant (L D d : ℝ) :=
  coefficient L D d * (∫ x, envelope d x) + 1

theorem tailConstant_pos (L D d : ℝ) : 0 < tailConstant L D d := by
  have he : 0 ≤ ∫ x, envelope d x := integral_nonneg fun x => by unfold envelope; positivity
  exact add_pos_of_nonneg_of_pos (mul_nonneg (coefficient_nonneg _ _ _) he) zero_lt_one

theorem integrated {L D d R : ℝ} {f : Velocity → ℝ} (hd : 0 < d) (hL : 0 < L)
    (hp : ∀ v, 0 < f v) (hs : ∀ v, ‖maxwellianScore f v‖ ≤ D * bracket v)
    (hg : ∀ᵐ v ∂volume, f v ≤ L * exp (-(4 * d) * ‖v‖ ^ 2))
    (hi : Integrable (continuumPairDensity f)) (hI : Integrable (landauDissipationDensity f))
    (hR : 0 < R) :
    (∫ x, continuumPairDensity f x) ≤ 16 * R ^ 3 * landauEntropyDissipation f +
      tailConstant L D d * exp (-d * R ^ 2) := by
  have h₁ : ∀ᵐ x : Velocity × Velocity ∂volume,
      f x.1 ≤ L * exp (-(4 * d) * ‖x.1‖ ^ 2) :=
    Measure.quasiMeasurePreserving_fst.ae hg
  have h₂ : ∀ᵐ x : Velocity × Velocity ∂volume,
      f x.2 ≤ L * exp (-(4 * d) * ‖x.2‖ ^ 2) :=
    Measure.quasiMeasurePreserving_snd.ae hg
  have he : Integrable (envelope d) :=
    (gaussian_integrable_velocity hd).mul_prod (gaussian_integrable_velocity hd)
  have h₃ := hI.const_mul (8 * R ^ 3)
  have h₄ := he.const_mul (coefficient L D d * exp (-d * R ^ 2))
  refine (integral_mono_ae hi (h₃.add'' h₄) ?_).trans ?_
  · filter_upwards [h₁,h₂] with x hx hy
    exact pointwise hd hL hp hs x hx hy hR
  rw [integral_add h₃ h₄, integral_const_mul, integral_const_mul, landauEntropyDissipation,
    tailConstant]
  linarith only [exp_pos (-d * R ^ 2)]

end DissipationCutoff

/-- Truncate at relative speed 2R. The exponential rate can be taken to
be one quarter of the exponent in the original Gaussian upper bound. -/
theorem dissipation_cutoff (a : InitialBounds) (b : LandauBounds) :
    ∃ A > (0 : ℝ), ∃ d > (0 : ℝ), ∀ u, ClassicalInputs a b u →
      ∀ t, 0 < t → Integrable (continuumPairDensity (u t)) →
      ∀ R : ℝ, 0 < R →
      (∫ x, continuumPairDensity (u t) x) ≤ 16 * R ^ 3 * landauEntropyDissipation (u t) +
        A * exp (-d * R ^ 2) := by
  have hd : 0 < b.α / 4 := div_pos b.α_pos (by norm_num)
  refine ⟨DissipationCutoff.tailConstant b.A (b.G + 1) (b.α / 4),
    DissipationCutoff.tailConstant_pos _ _ _, b.α / 4, hd, ?_⟩
  intro u h t ht hi R hR
  have hp := h.pos t ht.le
  have hf := (h.space t ht).differentiable (by simp)
  refine DissipationCutoff.integrated hd b.A_pos hp ?_ ?_ hi (h.entropy_identity t ht).1 hR
  · intro v
    rw [maxwellianScore, logGradient_maxwellian_ratio hf hp, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h.flux t ht).gradient v) (norm_le_bracket v))
  · rw [show 4 * (b.α / 4) = b.α by ring]
    exact h.upper t ht.le

end FengWangKac
