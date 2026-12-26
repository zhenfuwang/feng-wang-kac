import FengWangKac.Renyi
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The power estimate for the Rényi divergences in Lemma 6.1

A Gaussian bound at twice the order increment allows a direct interpolation
with the L¹ distance. Young's inequality, optimized after integration,
gives exponent 1/2 in both directions. The proof includes the case of
zero distance, and all constants depend only on the Gaussian bounds.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {f g : Velocity → ℝ} {l L r : ℝ}

/-- Two-sided Gaussian bounds of Proposition 1.6 with common constants. -/
structure GaussianProfile (l L : ℝ) (f : Velocity → ℝ) : Prop extends PositiveDensity f where
  lower : ∀ᵐ v ∂volume, l * exp (-L * ‖v‖ ^ 2) ≤ f v
  upper : ∀ᵐ v ∂volume, f v ≤ L * exp (-l * ‖v‖ ^ 2)

/-- One-particle distance in the convention of the paper. -/
def velocityL1 (f g : Velocity → ℝ) : ℝ := ∫ v, |f v - g v|

theorem velocityL1_nonneg (f g : Velocity → ℝ) : 0 ≤ velocityL1 f g :=
  integral_nonneg fun _ => abs_nonneg _

theorem velocityL1_comm (f g : Velocity → ℝ) : velocityL1 f g = velocityL1 g f := by
  unfold velocityL1
  simp_rw [abs_sub_comm (f _) (g _)]

/-- A moment bound whenever the increment satisfies `r * L ≤ l / 2`. -/
def renyiGaussianBound (l L r : ℝ) : ℝ :=
  L * exp (r * (log L - log l)) *
    (π / (l / 2)) ^ (Module.finrank ℝ Velocity / 2 : ℝ)

theorem renyiGaussianBound_pos (hl : 0 < l) (hL : 0 < L) (r : ℝ) :
    0 < renyiGaussianBound l L r := by
  unfold renyiGaussianBound
  positivity

theorem renyiMoment_of_gaussian (hl : 0 < l) (hL : 0 < L) (hr : 0 ≤ r) (hsmall : r * L ≤ l / 2)
    (hf : GaussianProfile l L f) (hg : GaussianProfile l L g) :
    Integrable (renyiIntegrand r f g) ∧ renyiMoment r f g ≤ renyiGaussianBound l L r := by
  let A := L * exp (r * (log L - log l))
  have heq := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Velocity)
    (by positivity : 0 < l / 2)
  have hi : Integrable (fun v : Velocity => exp (-(l / 2) * ‖v‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (heq.trans_ne (by positivity))
  have hbound : renyiIntegrand r f g ≤ᵐ[volume] fun v => A * exp (-(l / 2) * ‖v‖ ^ 2) := by
    filter_upwards [hf.upper, hg.lower] with v h₁ h₂
    have hup := log_le_log (hf.pos v) h₁
    have hlo := log_le_log (mul_pos hl (exp_pos _)) h₂
    rw [log_mul hL.ne' (exp_pos _).ne', log_exp] at hup
    rw [log_mul hl.ne' (exp_pos _).ne', log_exp] at hlo
    have hratio : log (f v / g v) ≤ log L - log l + L * ‖v‖ ^ 2 := by
      rw [log_div (hf.pos v).ne' (hg.pos v).ne']
      linarith only [hup, hlo, mul_nonneg hl.le (sq_nonneg ‖v‖)]
    calc
      renyiIntegrand r f g v ≤ L * exp (-l * ‖v‖ ^ 2) * exp (r * log (f v / g v)) :=
        mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
      _ ≤ A * exp (-(l / 2) * ‖v‖ ^ 2) := by
        unfold A
        rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hL.le
        linarith only [mul_le_mul_of_nonneg_left hratio hr,
          mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖v‖)]
  have im : AEStronglyMeasurable (renyiIntegrand r f g) volume :=
    (hf.integrable.aemeasurable.mul
      (((hf.integrable.aemeasurable.div hg.integrable.aemeasurable).log).const_mul r).exp).aestronglyMeasurable
  have it : Integrable (renyiIntegrand r f g) := by
    refine (hi.const_mul A).mono' im ?_
    filter_upwards [hbound] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ renyiIntegrand r f g v from
      mul_nonneg (hf.pos v).le (exp_pos _).le)]
    exact hv
  refine ⟨it, (integral_mono_ae it (hi.const_mul A) hbound).trans_eq ?_⟩
  rw [integral_const_mul, heq]
  rfl

private theorem renyi_young {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hδ : 0 ≤ δ) :
    2 * δ * (x * exp (r * log (x / y)) - x) ≤
      |x - y| + δ ^ 2 * (x * exp (2 * r * log (x / y))) := by
  let a := exp (r * log (x / y))
  have ha : exp (2 * r * log (x / y)) = a ^ 2 := by
    unfold a
    rw [mul_assoc, two_mul, exp_add, sq]
  rw [ha]
  rcases le_total x y with hxy | hyx
  · have he : exp (r * log (x / y)) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hr (log_nonpos (div_pos hx hy).le ((div_le_one hy).mpr hxy)))
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (mul_le_of_le_one_right hx.le he))).trans (by positivity)
  · have hl := log_nonneg ((one_le_div hy).mpr hyx)
    have hay : a * y ≤ x := (le_div_iff₀ hy).mp
      ((exp_le_exp.mpr (mul_le_of_le_one_left hl hr')).trans_eq (exp_log (div_pos hx hy)))
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    change 2 * δ * (x * a - x) ≤ _
    linarith only [mul_nonneg (sub_nonneg.mpr hyx) (sq_nonneg (1 - δ * a)),
      mul_nonneg (sq_nonneg (δ * a)) hy.le, mul_le_mul_of_nonneg_left hay hδ]

/-- Interpolate with the Rényi moment at twice the increment. The auxiliary
parameter is optimized without division by the L¹ distance. -/
theorem renyi_interpolation {K : ℝ} (hK : 0 < K) (hr : 0 < r) (hr' : r ≤ 1)
    (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hi : Integrable (renyiIntegrand r f g)) (hj : Integrable (renyiIntegrand (2 * r) f g))
    (hbound : renyiMoment (2 * r) f g ≤ K) :
    renyiDivergence r f g ≤ √K / r * (velocityL1 f g) ^ (1 / 2 : ℝ) := by
  have hm := renyiMoment_one_le hr hf hg hi
  let δ := (renyiMoment r f g - 1) / K
  have hδ := div_nonneg (sub_nonneg.mpr hm) hK.le
  have hpoint : (fun v => 2 * δ * (renyiIntegrand r f g v - f v)) ≤ᵐ[volume]
      fun v => |f v - g v| + δ ^ 2 * renyiIntegrand (2 * r) f g v := by
    filter_upwards with v
    exact renyi_young (hf.pos v) (hg.pos v) hr.le hr' hδ
  have iD : Integrable (fun v => |f v - g v|) := (hf.integrable.sub hg.integrable).abs
  have h := integral_mono_ae ((hi.sub hf.integrable).const_mul (2 * δ))
    (iD.add (hj.const_mul (δ ^ 2))) hpoint
  rw [integral_const_mul, integral_sub' hi hf.integrable, hf.mass,
    integral_add' iD (hj.const_mul (δ ^ 2)), integral_const_mul] at h
  change 2 * δ * (renyiMoment r f g - 1) ≤
    velocityL1 f g + δ ^ 2 * renyiMoment (2 * r) f g at h
  have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)))
  have hs : (renyiMoment r f g - 1) ^ 2 ≤ K * velocityL1 f g := by
    unfold δ at h'
    field_simp at h'
    linarith only [h']
  have hs' := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (sub_nonneg.mpr hm), Real.sqrt_mul hK.le, Real.sqrt_eq_rpow (velocityL1 f g)] at hs'
  refine (div_le_div_of_nonneg_right
    ((log_le_sub_one_of_pos (zero_lt_one.trans_le hm)).trans hs') hr.le).trans_eq ?_
  ring

/-- A common increment for the two directions of Lemma 6.1. -/
def renyiIncrement (l L : ℝ) : ℝ := min 1 (l / (4 * L))

theorem renyiIncrement_pos (hl : 0 < l) (hL : 0 < L) : 0 < renyiIncrement l L := by
  unfold renyiIncrement
  positivity

private theorem increment_small (hl : 0 < l) (hL : 0 < L) :
    renyiIncrement l L * L ≤ l / 2 ∧ 2 * renyiIncrement l L * L ≤ l / 2 := by
  have h : renyiIncrement l L ≤ l / (4 * L) := min_le_right _ _
  have hs := (le_div_iff₀ (by positivity : 0 < 4 * L)).mp h
  constructor <;> linarith

theorem renyiIntegrable (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hg : GaussianProfile l L g) :
    Integrable (renyiIntegrand (renyiIncrement l L) f g) :=
  (renyiMoment_of_gaussian hl hL (renyiIncrement_pos hl hL).le (increment_small hl hL).1 hf hg).1

def renyiPowerConstant (l L : ℝ) : ℝ :=
  2 * (√(renyiGaussianBound l L (2 * renyiIncrement l L)) / renyiIncrement l L)

theorem renyiPowerConstant_pos (hl : 0 < l) (hL : 0 < L) : 0 < renyiPowerConstant l L :=
  mul_pos zero_lt_two (div_pos (Real.sqrt_pos.mpr (renyiGaussianBound_pos hl hL _))
    (renyiIncrement_pos hl hL))

/-- The second estimate of Lemma 6.1 with explicit constants and exponent 1/2. -/
theorem renyi_power_bound (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hg : GaussianProfile l L g) :
    renyiDivergence (renyiIncrement l L) f g + renyiDivergence (renyiIncrement l L) g f ≤
      renyiPowerConstant l L * (velocityL1 f g) ^ (1 / 2 : ℝ) := by
  have hr := renyiIncrement_pos hl hL
  have h {x y : Velocity → ℝ} (hx : GaussianProfile l L x) (hy : GaussianProfile l L y) :
      renyiDivergence (renyiIncrement l L) x y ≤
        √(renyiGaussianBound l L (2 * renyiIncrement l L)) / renyiIncrement l L *
          (velocityL1 x y) ^ (1 / 2 : ℝ) := by
    obtain ⟨hj, hb⟩ := renyiMoment_of_gaussian hl hL (by positivity)
      (increment_small hl hL).2 hx hy
    exact renyi_interpolation (renyiGaussianBound_pos hl hL _) hr (min_le_left _ _)
      hx.toPositiveDensity hy.toPositiveDensity (renyiIntegrable hl hL hx hy) hj hb
  have hg' := h hg hf
  rw [velocityL1_comm g f] at hg'
  exact (add_le_add (h hf hg) hg').trans_eq (by unfold renyiPowerConstant; ring)

end FengWangKac
