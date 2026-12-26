import FengWangKac.BarrierLandau
import FengWangKac.Initial
import FengWangKac.RenyiGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform Gaussian lower bound for Landau–Coulomb

Section 2.1 of Feng and Wang, arXiv:2612.05077v1. We combine the initial
bound from Assumption 1.2 with two parabolic comparisons. The cited
relaxation input is needed only on the unit ball. The constants are
chosen before the solution, using numerical bounds common to all profiles.
-/

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace FengWangKac

/-- The part of the cited uniform relaxation estimate needed in Section 2.1. -/
def LocalMaxwellianDecay (D rate s : ℝ) (f : ℝ → Velocity → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ v : Velocity, ‖v‖ ≤ 1 →
    |f t v - maxwellian v| ≤ D * exp (-rate * t ^ s)

private def ballFloor : ℝ := maxwellianScale⁻¹ * exp (-(1 / 2 : ℝ)) / 2

private theorem ballFloor_pos : 0 < ballFloor :=
  half_pos (mul_pos (inv_pos.mpr maxwellianScale_pos) (exp_pos _))

private theorem twice_ballFloor_le {v : Velocity} (hv : ‖v‖ ≤ 1) :
    2 * ballFloor ≤ maxwellian v := by
  rw [ballFloor, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), maxwellian]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (inv_pos.mpr maxwellianScale_pos).le
  nlinarith [norm_nonneg v]

/-- One time threshold works for all solutions obeying the same local rate. -/
theorem eventual_maxwellian_floor (D : ℝ) {rate s : ℝ} (hrate : 0 < rate) (hs : 0 < s) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ f, LocalMaxwellianDecay D rate s f →
      ∀ t, T ≤ t → ∀ v : Velocity, ‖v‖ ≤ 1 →
      maxwellianScale⁻¹ * exp (-(1 / 2 : ℝ)) / 2 ≤ f t v := by
  have hlim : Tendsto (fun t : ℝ => D * exp (-rate * t ^ s)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, neg_mul] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop hrate (tendsto_rpow_atTop hs))).const_mul D
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds ballFloor_pos))
  refine ⟨max 0 R, le_max_left _ _, ?_⟩
  intro f hdec t ht v hv
  have hsmall : D * exp (-rate * t ^ s) < ballFloor := hR t ((le_max_right _ _).trans ht)
  have hdiff := (abs_le.mp (hdec t ((le_max_left _ _).trans ht) v hv)).1
  change ballFloor ≤ f t v
  linarith only [hdiff, hsmall, twice_ballFloor_le hv]

variable {C c rate s : ℝ}

/-- The lower Gaussian estimate of Proposition 1.6, including propagation
from the logarithmic gradient of the initial density. -/
theorem uniform_gaussian_lower (a : InitialBounds) (hC : 0 < C) (hc : 0 < c)
    (D : ℝ) (hrate : 0 < rate) (hs : 0 < s) :
    ∃ d > (0 : ℝ), ∃ b > (0 : ℝ), ∀ f σ, InitialDensity a (f 0) →
      IsClassicalLandauSolution f σ → LandauCoefficientBounds f C c →
      LocalMaxwellianDecay D rate s f →
      ∀ t, 0 ≤ t → ∀ v, d * exp (-b * ‖v‖ ^ 2) ≤ f t v := by
  obtain ⟨T, hT, hlate⟩ := eventual_maxwellian_floor D hrate hs
  let A := exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁)
  let B := 2 * a.L₁
  let κ := 2 * B * (3 * C) + 1
  let b := B + 3 * C / c
  let d := min ballFloor (A * exp (-B - κ * T))
  have hA : 0 < A := exp_pos _
  have hB : 0 < B := mul_pos zero_lt_two a.gradient_pos
  have hκ : 0 < κ := by unfold κ; positivity
  have hd : 0 < d := lt_min ballFloor_pos (mul_pos hA (exp_pos _))
  have hsmall : d ≤ A := (min_le_right _ _).trans (mul_le_of_le_one_right hA.le
    (exp_le_one_iff.mpr (by linarith only [hB, mul_nonneg hκ.le hT])))
  have hlarge : B < b := lt_add_of_pos_right _ (by positivity)
  have hbc : 3 * C < b * c := by
    unfold b
    rw [add_mul, div_mul_cancel₀ _ hc.ne']
    exact lt_add_of_pos_left _ (mul_pos hB hc)
  refine ⟨d, hd, b, hB.trans hlarge, ?_⟩
  intro f σ hinit h ha hdec
  apply h.stationary_gaussian_lower ha hd (hB.trans hlarge) hbc
  · intro v
    apply le_trans _ (hinit.gaussian_lower v)
    exact mul_le_mul hsmall (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hlarge.le) (sq_nonneg _))) (exp_pos _).le hA.le
  · intro t ht v hv
    rcases le_total T t with hTt | htT
    · exact (min_le_left _ _).trans (hlate f hdec t hTt v hv)
    · have hstart : ∀ w : Velocity, A * exp (-B * ‖w‖ ^ 2) ≤ f 0 w := hinit.gaussian_lower
      have hfinite := h.finite_gaussian_lower hC ha.upper hA hB hstart t ht v
      refine (min_le_right _ _).trans (le_trans ?_ hfinite)
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply exp_le_exp.mpr
      have hv₂ : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
      change -B - κ * T ≤ -B * ‖v‖ ^ 2 - κ * t
      linarith only [mul_le_mul_of_nonneg_left hv₂ hB.le, mul_le_mul_of_nonneg_left htT hκ.le]

/-- Combine the proved lower bound with unit mass and the cited Gaussian
upper estimate to supply the profiles used by Sections 3 and 6. -/
theorem uniform_gaussian_profile (a : InitialBounds) (hC : 0 < C) (hc : 0 < c)
    (D : ℝ) (hrate : 0 < rate) (hs : 0 < s) {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∀ f σ, InitialDensity a (f 0) →
      IsClassicalLandauSolution f σ → LandauCoefficientBounds f C c →
      LocalMaxwellianDecay D rate s f → (∀ t, 0 ≤ t → (∫ v, f t v) = 1) →
      (∀ t, 0 ≤ t → ∀ᵐ v ∂volume, f t v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      ∀ t, 0 ≤ t → GaussianProfile l U (f t) := by
  obtain ⟨d, hd, b, hb, hlower⟩ := uniform_gaussian_lower a hC hc D hrate hs
  refine ⟨min d α, lt_min hd hα, max b A, hb.trans_le (le_max_left _ _), ?_⟩
  intro f σ hinit h ha hdec hm hup t ht
  have hlo := hlower f σ hinit h ha hdec t ht
  refine ⟨⟨fun v => (mul_pos hd (exp_pos _)).trans_le (hlo v), hm t ht⟩, ?_, ?_⟩
  · filter_upwards with v
    exact le_trans (mul_le_mul (min_le_left _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (sq_nonneg _)))
      (exp_pos _).le hd.le) (hlo v)
  · filter_upwards [hup t ht] with v hv
    exact hv.trans (mul_le_mul (le_max_right _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _)))
      (exp_pos _).le (hA.le.trans (le_max_right _ _)))

end FengWangKac
