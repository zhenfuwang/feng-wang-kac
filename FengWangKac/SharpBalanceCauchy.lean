import FengWangKac.SharpBalanceRows
import FengWangKac.SharpCrossPotential
import FengWangKac.SharpSmoothMixed
import FengWangKac.SharpFirstEntropy

/-! # Testing the anisotropic action and the shifted entropy -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


theorem cauchy {α : Type*} [MeasurableSpace α] {ν : Measure α} {a b c : α → ℝ}
    (ha : Integrable a ν) (hb : AEMeasurable b ν) (hc : Integrable c ν)
    (h : ∀ v, 0 ≤ a v ∧ 0 ≤ c v ∧ b v ^ 2 ≤ a v * c v)
    (hd : (∫ v, a v ∂ν) ≤ D) (he : (∫ v, c v ∂ν) ≤ B) :
    Integrable b ν ∧ |∫ v, b v ∂ν| ≤ √D * √B := by
  obtain ⟨hi,hi'⟩ := integral_cauchy_of_measurable ha hb hc (ae_of_all ν h)
  refine ⟨hi,?_⟩
  rw [← sqrt_sq_eq_abs,← sqrt_mul ((integral_nonneg fun v => (h v).1).trans hd)]
  exact sqrt_le_sqrt (hi'.trans (mul_le_mul hd he (integral_nonneg fun v => (h v).2.1)
    ((integral_nonneg fun v => (h v).1).trans hd)))

open Rosenthal Ghost in
theorem metric_mean (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Integrable (fun v => ‖φ v‖) μ ∧ (∫ v, ‖φ v‖ ∂μ) ≤ √D * √(bracketCost l L 3) := by
  intro μ
  obtain ⟨hi,hb⟩ := t.budget h
  have hv := (eval_integral hi (firstIndex h.positive)).symm.trans_le (hb.plain _)
  obtain ⟨hj,hk⟩ := bracket_power h.lower h.upper h.profile (by decide : 0 < 3)
  have hw (v) : 0 ≤ cost φ v ∧ 0 ≤ bracket v ^ 3 ∧ ‖φ v‖ ^ 2 ≤ cost φ v * bracket v ^ 3 :=
    ⟨metricSq_nonneg _ _,pow_nonneg (bracket_pos _).le _,(Cross.metric_major v _).trans_eq
      (mul_comm _ _)⟩
  obtain ⟨hi',he⟩ := cauchy hi t.cont.norm.aemeasurable hj hw hv hk
  exact ⟨hi',(le_abs_self _).trans he⟩

theorem metric_test (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hy : Measurable Y) (hi : Integrable (fun v => bracket v^3 * ‖Y v‖^2 * g v))
    (hb : (∫ v, bracket v^3 * ‖Y v‖^2 * g v) ≤ B) :
    Integrable (fun v => ⟪φ v,Y v⟫_ℝ * g v) ∧
    |∫ v, ⟪φ v,Y v⟫_ℝ * g v| ≤ √D * √B := by
  have hm : Measurable (fun v => ⟪φ v,Y v⟫_ℝ) :=
    (show Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) from
      continuous_fst.inner continuous_snd).measurable.comp (t.cont.measurable.prodMk hy)
  refine cauchy t.cost_int (hm.aemeasurable.mul t.int.aemeasurable) hi ?_ t.bound hb
  intro v
  have hg := t.pos v
  have hf := h.profile.pos v
  have hv := bracket_pos v
  have hc : 0 ≤ cost φ v := metricSq_nonneg _ _
  refine ⟨by positivity,by positivity,?_⟩
  rw [mul_pow,← sq_abs]
  calc
    _ ≤ (‖φ v‖ * ‖Y v‖)^2 * g v^2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _) (sq_nonneg _)
    _ ≤ bracket v^3 * cost φ v * ‖Y v‖^2 * g v^2 := by
      rw [mul_pow]
      gcongr
      exact Cross.metric_major v _
    _ = cost φ v * g v * (bracket v^3 * ‖Y v‖^2 * g v) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hf.le

theorem variation (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    {b : Velocity → ℝ} (hm : Measurable b)
    (hi : Integrable (fun v => b v^2 * (g v+f v)))
    (hb : (∫ v, b v^2 * (g v+f v)) ≤ B) :
    Integrable (fun v => b v * (g v-f v)) ∧
    |∫ v, b v * (g v-f v)| ≤ √(6 * First.entropy g f) * √B := by
  have ha := (First.compare t.positive h.pair h.profile.toPositiveDensity t.marginal).1
  have hu := t.int.aemeasurable.sub h.profile.toPositiveDensity.integrable.aemeasurable
  refine cauchy (ha.const_mul 6) (hm.aemeasurable.mul hu) hi ?_ ?_ hb
  · intro v
    have hg := t.pos v
    have hf := h.profile.pos v
    obtain ⟨hp,_,_,he⟩ := First.value_bounds hg hf
    refine ⟨by positivity,by positivity,?_⟩
    rw [mul_pow]
    have hw := (div_le_iff₀ (by positivity : 0 < g v+f v)).mp he
    exact (mul_le_mul_of_nonneg_left hw (sq_nonneg (b v))).trans_eq (by ring)
  · rw [integral_const_mul]; exact le_rfl

end FengWangKac.Sharp.Balance
