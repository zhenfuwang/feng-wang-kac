import FengWangKac.SharpGroupBlock
import FengWangKac.SharpSmoothMixed

/-! # Moments for products on one sample and for bounded centered averages -/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {n r : ℕ}
  {f g : α → ℝ} {B C : ℝ}

theorem Moment.cauchy (hf : Moment μ (r*2) f B) (hg : Moment μ (r*2) g C) :
    Moment μ r (fun x => f x * g x) (B*C) := by
  have hm : AEMeasurable (fun x => (f x * g x)^r) μ := (hf.meas.mul hg.meas).pow_const _
  have hx (x) : ((f x * g x)^r)^2 = f x ^ (r*2) * g x ^ (r*2) := by
    rw [← pow_mul,mul_pow]
  have hp (x) : 0 ≤ f x ^ (r*2) := by rw [pow_mul]; exact sq_nonneg _
  have hq (x) : 0 ≤ g x ^ (r*2) := by rw [pow_mul]; exact sq_nonneg _
  obtain ⟨hi,hb⟩ := integral_cauchy_of_measurable hf.integ hm hg.integ
    (ae_of_all _ fun x => ⟨hp x,hq x,(hx x).le⟩)
  refine ⟨mul_nonneg hf.scale hg.scale,(hf.pos.and hg.pos).mono (fun _ h => mul_nonneg h.1 h.2),
    hf.meas.mul hg.meas,hi,?_⟩
  apply le_of_sq_le_sq _ (pow_nonneg (mul_nonneg hf.scale hg.scale) _)
  rw [← pow_mul,mul_pow]
  exact hb.trans (mul_le_mul hf.bound hg.bound (integral_nonneg hq) (pow_nonneg hf.scale _))

variable [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {U : α → E}

theorem bounded_average (hn : 0 < n) (hr : 0 < r) (hm : StronglyMeasurable U)
    (hi : Integrable U μ) (he : (∫ x, U x ∂μ) = 0) (hb : ∀ x, ‖U x‖^2 ≤ B) (hp : 0 ≤ B) :
    Moment (law μ n) r (fun X => ‖(n:ℝ)⁻¹ • ∑ i, U (X i)‖^2)
      (copyCost r * B / n) := by
  let u := repeated n U
  have hu : Moment (law μ n) r (fun _ => n*B) (n*B) := by
    have h₀ : 0 ≤ (n:ℝ)*B := by positivity
    exact ⟨h₀,ae_of_all _ fun _ => h₀,aemeasurable_const,integrable_const _,by simp⟩
  have hw : Moment (law μ n) r (weight u) (n*B) := by
    refine hu.of_le ?_ (ae_of_all _ fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (ae_of_all _ fun X => ?_)
    · exact (Finset.measurable_fun_sum (f := fun i (X : Fin n → α) => ‖U (X i)‖^2)
        univ fun i _ => ((hm.comp_measurable (measurable_pi_apply i)).norm.measurable.pow_const
          2)).aemeasurable
    exact (sum_le_sum (s := univ) fun i _ => hb (X i)).trans_eq (by simp [nsmul_eq_mul])
  have hy := centered_moment (repeated_integrable hi n)
    (difference_moment hr (repeated_value hm n) hw)
  have hh := hy.scale_left (sq_nonneg (n:ℝ)⁻¹)
  rw [show ((n:ℝ)⁻¹)^2 * (copyCost r * (n*B)) = copyCost r * B / n by field_simp] at hh
  rw [repeated_integral hi,he,smul_zero] at hh
  simpa only [sub_zero,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,value,repeated] using hh

end FengWangKac.Sharp.Ghost
