import FengWangKac.SharpCubicMoment

/-!
# A conditional scalar square estimate with a radial weight

For a pivot of size x, the admissible tilts have radius a/x. We
compensate by multiplying the variance scale by x, keeping the
required cap on the empirical sum linear in the particle count.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp

variable {a B D x : ℝ} {N : ℕ} {X f : Velocity → ℝ} {S : Set (Configuration N)}

def radialTilt (D : ℝ) := 1 / (64 * D ^ 2)
def radialConstant (B D : ℝ) := exp (B ^ 2 / (32 * D ^ 2)) * (1 + 4 * exp 1)

private theorem shift_square {y d n : ℝ} (hx : 1 ≤ x) (hn : 1 ≤ n)
    (hD : 0 < D) (hd : |d| ≤ B) :
    radialTilt D * n / x * (n⁻¹ * (y + d)) ^ 2 ≤
      B ^ 2 / (32 * D ^ 2) + (y / (4 * (D * √x * √n))) ^ 2 / 2 := by
  have hx' := zero_lt_one.trans_le hx
  have hn' := zero_lt_one.trans_le hn
  have hh : d^2 ≤ B^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hb := hh.trans (le_mul_of_one_le_right (sq_nonneg B) (one_le_mul_of_one_le_of_one_le hx hn))
  rw [radialTilt,div_pow,mul_pow (4:ℝ),mul_pow (D*√x),mul_pow D,
    sq_sqrt hx'.le,sq_sqrt hn'.le]
  field_simp
  linarith only [hb,sq_nonneg (y-d)]

theorem scalar_partition {d : ℝ} (ha : 0 < a) (hD : 0 < D) (hx : 1 ≤ x)
    (hX : Measurable X) (hm : LocalMomentBound volume f X (a/x) (D*√x))
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1) (hS : MeasurableSet S)
    (hcap : ∀ V ∈ S, |∑ j, X (V j)| ≤ 4*a*D^2*(N+1:ℝ)) (hd : |d| ≤ B) :
    let U := S.indicator (fun V => radialTilt D * (N+1:ℝ) / x *
      ((N+1:ℝ)⁻¹ * ((∑ j, X (V j)) + d)) ^ 2)
    Integrable (fun V => exp (U V) * tensorDensity f V) ∧
      (∫ V, exp (U V) * tensorDensity f V) ≤ radialConstant B D := by
  intro U
  have hx' := zero_lt_one.trans_le hx
  let Y (V : Configuration N) := ∑ j, X (V j)
  let A := S.indicator (fun V => (Y V / (4 * (D*√x*√(N+1:ℝ)))) ^ 2 / 2)
  have hY : Measurable Y :=
    measurable_fun_sum _ fun i _ => hX.comp (measurable_pi_apply i)
  have hh : ∀ V ∈ S, |Y V| ≤ 4*(a/x)*(D*√x*√(N+1:ℝ))^2 := by
    intro V hv
    refine (hcap V hv).trans_eq ?_
    rw [mul_pow,mul_pow,sq_sqrt hx'.le,sq_sqrt (by positivity)]
    field_simp
  obtain ⟨hi,hu⟩ := ((hm.sum hf N).square_exponential (by positivity) (by positivity)
    (tensorDensity_nonneg_ae hf) (tensorDensity_mass_one h1) hY hS hh)
  let L := exp (B ^ 2 / (32 * D ^ 2))
  let g (V : Configuration N) := L * (exp (A V) * tensorDensity f V)
  have hU : Measurable U :=
    (measurable_const.mul ((measurable_const.mul (hY.add_const d)).pow_const 2)).indicator hS
  have hT := tensorDensity_integrable (N := N)
    (Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero))
  have hz : ∀ᵐ V ∂volume, exp (U V) * tensorDensity f V ≤ g V := by
    filter_upwards [tensorDensity_nonneg_ae hf] with V hv
    unfold g L
    rw [← mul_assoc,← exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hv
    by_cases hs : V ∈ S
    · simp only [U,A,Y,Set.indicator_of_mem hs]
      exact shift_square hx (by simp) hD hd
    simp only [U,A,Set.indicator_of_notMem hs,add_zero]
    positivity
  have ig : Integrable g := hi.const_mul L
  have ht : Integrable (fun V => exp (U V) * tensorDensity f V) := by
    refine ig.mono' (hU.exp.aestronglyMeasurable.mul hT.aestronglyMeasurable) ?_
    filter_upwards [tensorDensity_nonneg_ae hf,hz] with V hv hv'
    rwa [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hv)]
  refine ⟨ht,(integral_mono_ae ht ig hz).trans ?_⟩
  unfold g
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu (exp_pos _).le

end FengWangKac.Sharp
