import FengWangKac.SharpTailBasic
import FengWangKac.KacRoundErrorWeighted

/-!
# Mixed power estimate for the first marginal comparison

At the midpoint exponent (1+p)/2, Cauchy–Schwarz uses only the
fourth centered moment under the smoothed particle law, in addition
to the global p-th moment of the smoothed likelihood ratio.
-/

noncomputable section
open Real MeasureTheory

namespace FengWangKac.Sharp

variable {N : ℕ} {F P G : Configuration N → ℝ} {p x y z : ℝ}

theorem integral_cauchy_of_measurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c : α → ℝ} (ia : Integrable a μ) (mb : AEMeasurable b μ) (ic : Integrable c μ)
    (h : ∀ᵐ z ∂μ, 0 ≤ a z ∧ 0 ≤ c z ∧ b z ^ 2 ≤ a z * c z) :
    Integrable b μ ∧ (∫ z, b z ∂μ) ^ 2 ≤ (∫ z, a z ∂μ) * (∫ z, c z ∂μ) := by
  have ib : Integrable b μ := by
    refine (ia.add'' ic).mono' mb.aestronglyMeasurable ?_
    filter_upwards [h] with z hz
    rw [Real.norm_eq_abs,abs_le]
    obtain ⟨ha,hc,he⟩ := hz
    constructor <;> nlinarith [sq_nonneg (a z - c z)]
  exact ⟨ib,KacRoundError.integral_cauchy ia ib ic h⟩

theorem mixed_power_identity (hy : 0 < y) (hz : 0 < z) (x p : ℝ) :
    (z * (y/z)^((1+p)/2) * (x/y-1)^2)^2 =
      (z * (y/z)^p) * (|x/y-1| ^ (4:ℝ) * y) := by
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (div_pos hy hz).le,
    show (1+p)/2 * (↑(2:ℕ) : ℝ) = 1+p by norm_num,
    Real.rpow_add (div_pos hy hz),Real.rpow_one,show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,
    (show Even 4 by exact ⟨2,rfl⟩).pow_abs]
  field_simp

theorem mixed_power_bound
    (hf : Integrable F) (hp : Integrable P) (hg : Integrable G)
    (hy : ∀ᵐ V ∂volume, 0 < P V) (hz : ∀ᵐ V ∂volume, 0 < G V)
    (hi : Integrable (powerDensity P G p))
    (hj : Integrable (fun V => |F V / P V - 1| ^ (4:ℝ) * P V)) :
    Integrable (fun V => powerDensity P G ((1+p)/2) V * (F V / P V - 1)^2) ∧
    (∫ V, powerDensity P G ((1+p)/2) V * (F V / P V - 1)^2)^2 ≤
      (∫ V, powerDensity P G p V) * ∫ V, |F V / P V - 1| ^ (4:ℝ) * P V := by
  have h₁ := hf.aemeasurable
  have h₂ := hp.aemeasurable
  have h₃ := hg.aemeasurable
  refine integral_cauchy_of_measurable hi ?_ hj ?_
  · exact (h₃.mul ((h₂.div h₃).pow_const _)).mul
      (((h₁.div h₂).sub aemeasurable_const).pow_const _)
  filter_upwards [hy,hz] with V hv hw
  exact ⟨mul_nonneg hw.le (Real.rpow_nonneg (div_pos hv hw).le _),
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hv.le,
    (mixed_power_identity hv hw _ _).le⟩

end FengWangKac.Sharp
