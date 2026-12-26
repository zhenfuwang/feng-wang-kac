import FengWangKac.KacRoundGradientWeighted
import FengWangKac.KacRoundError

/-!
# Angular commutator estimates for integrable densities

The factor from the original mollifier in the squared kernel compensates
the denominator in entropy dissipation. The enlarged mollifier gives an
integrable majorant without an upper bound on the density.
-/

noncomputable section

open MeasureTheory Set

namespace FengWangKac

open KacAngular KacRoundError

variable {N : ℕ} {L : Set (Configuration N)} {i j : Fin N}

theorem KacRoundError.kernel_weighted (hL : IsCompact L)
    (hs : ∀ W ∈ L, Function.Injective W) (hij : i ≠ j) (k : Fin 3) :
    ∃ B > (0 : ℝ), ∀ (n : ℕ) (V : Configuration N),
      (∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) → ∀ W,
      errorKernel i j k n V W ^ 2 ≤ B * roundBump n (V-W) * roundMajor n (V-W) := by
  obtain ⟨C,hC,hg⟩ := roundBump_gradient_weighted N
  obtain ⟨M,hM,hm⟩ := uniform_increment hL hs hij
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn (field i j k).continuous.continuousOn
  let R := |B| + 1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨4 * C * R ^ 2 * M ^ 2,by positivity,fun n V hb W => ?_⟩
  have hz := roundMajor_nonneg n (V-W)
  have hp := roundBump_nonneg n (V-W)
  by_cases hw : W ∈ tsupport (shifted n V)
  · have hV := hb V (by rw [sub_self,norm_zero]; positivity)
    have hr : ‖field i j k V‖ ≤ R :=
      (hB V hV).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    have he : dKernel i j k n V W ^ 2 ≤
        4 * C * ((n:ℝ) + 1) ^ 2 * roundBump n (V-W) * roundMajor n (V-W) * R ^ 2 := by
      rw [dKernel_inner,← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
      rw [mul_pow]
      apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _) (by positivity)
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      nlinarith only [hg n (V-W) i,hg n (V-W) j,
        sq_nonneg (‖particleGradient (roundBump n) i (V-W)‖ -
          ‖particleGradient (roundBump n) j (V-W)‖)]
    have hinc := (hm V _ hb W (shift_support hw)).trans
      (mul_le_mul_of_nonneg_left (shift_support hw) hM.le)
    rw [errorKernel,mul_pow,← sq_abs (coeff i j W - coeff i j V)]
    refine (mul_le_mul he (pow_le_pow_left₀ (abs_nonneg _) hinc 2)
      (sq_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  · rw [errorKernel,dKernel_zero hw,zero_mul,zero_pow (by decide : 2 ≠ (0:ℕ))]
    positivity

private theorem quadratic_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : b ^ 2 ≤ a * c) (x : ℝ) : 0 ≤ a * (x*x) + 2*b*x + c := by
  rcases ha.eq_or_lt with he|hp
  · have hb : b = 0 := by nlinarith
    simpa only [← he,hb,zero_mul,mul_zero,zero_add]
  · apply nonneg_of_mul_nonneg_right _ hp
    nlinarith only [h,sq_nonneg (a*x + b)]

/-- A pointwise Cauchy-Schwarz bound passes to averages, including
the case of a vanishing diagonal entry. -/
theorem KacRoundError.integral_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c : α → ℝ} (ia : Integrable a μ) (ib : Integrable b μ) (ic : Integrable c μ)
    (h : ∀ᵐ z ∂μ, 0 ≤ a z ∧ 0 ≤ c z ∧ b z ^ 2 ≤ a z * c z) :
    (∫ z, b z ∂μ) ^ 2 ≤ (∫ z, a z ∂μ) * (∫ z, c z ∂μ) := by
  have hq (x : ℝ) : 0 ≤ (∫ z, a z ∂μ) * (x*x) + 2*(∫ z, b z ∂μ)*x + (∫ z, c z ∂μ) := by
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (ia.mul_const _) ((ib.const_mul _).mul_const _),
      ← integral_add ((ia.mul_const _).add'' ((ib.const_mul _).mul_const _)) ic]
    apply integral_nonneg_of_ae
    filter_upwards [h] with z hz
    exact quadratic_nonneg hz.1 hz.2.1 hz.2.2 x
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

/-- This estimate is uniform over all nonnegative integrable densities,
with no boundedness or strictly positive lower envelope required. -/
theorem angularError_weighted_bound (hL : IsCompact L)
    (hs : ∀ W ∈ L, Function.Injective W) (hij : i ≠ j) (k : Fin 3) :
    ∃ B > (0 : ℝ), ∀ F : Configuration N → ℝ, Integrable F →
      (∀ᵐ W ∂volume, 0 ≤ F W) → ∀ (n : ℕ) (V : Configuration N),
      (∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) →
      |angularError L F i j k n V| ^ 2 ≤ B * roundMollify n F V *
        (∫ W, roundMajor n (V-W) * F W) := by
  obtain ⟨B,hB,hk⟩ := kernel_weighted hL hs hij k
  refine ⟨B,hB,fun F hi hp n V hb => ?_⟩
  obtain ⟨hc,hsupp,_⟩ := cancellation (n := n) (V := V)
    (fun W hw => (hs W (hb W (shift_support hw))).ne hij) k
  have ib : Integrable (fun W => errorKernel i j k n V W * F W) :=
    hi.bdd_mul hc.aestronglyMeasurable (hsupp.exists_bound_of_continuous hc)
  rw [sq_abs,error_integral hL hs hij hi k hb,roundMollify,← integral_const_mul B]
  apply integral_cauchy ((roundMollify_integrand hi.locallyIntegrable n V).const_mul B)
    ib (roundMajor_integrand hi.locallyIntegrable n V)
  filter_upwards [hp] with W hw
  have h₁ := roundBump_nonneg n (V-W)
  have h₂ := roundMajor_nonneg n (V-W)
  refine ⟨by positivity,by positivity,?_⟩
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right (hk n V hb W) (sq_nonneg (F W))).trans_eq (by ring)

end FengWangKac
