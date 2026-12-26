import FengWangKac.EntropyCoercivityTruncation

/-!
# Normalizing the bounded part

A single truncation works for every nonnegative measurable test and
costs at most a factor of two in its integral.
-/

noncomputable section
open MeasureTheory Real Set Metric

namespace FengWangKac.EntropyCoercivity
open WeightedCovariance

def majorant (H : ℝ) := envelope (2 * threshold H)

theorem majorant_nonneg (H : ℝ) (v : Velocity) : 0 ≤ majorant H v := envelope_nonneg _ _

theorem majorant_integrable (H : ℝ) : Integrable (majorant H) := envelope_integrable _

structure Part (H : ℝ) (f g : Velocity → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ g v
  mass : (∫ v, g v) = 1
  bound : ∀ v, g v ≤ majorant H v
  le : ∀ v, g v ≤ 2 * f v
  test : ∀ φ : Velocity → ℝ,
    Integrable (fun w => φ w * f w) → Integrable (fun w => φ w * g w)

variable {f g : Velocity → ℝ} {H : ℝ}

theorem Part.integrable (h : Part H f g) : Integrable g :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

theorem Part.compare (h : Part H f g) {φ : Velocity → ℝ}
    (hp : ∀ w, 0 ≤ φ w) (hi : Integrable (fun w => φ w * f w)) :
    (∫ w, φ w * g w) ≤ 2 * ∫ w, φ w * f w := by
  rw [← integral_const_mul]
  refine integral_mono (h.test φ hi) (hi.const_mul 2) fun w => ?_
  dsimp only
  rw [mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (h.le w) (hp _)

theorem exists_part (hf : PositiveDensity f) (hc : Continuous f)
    (he : (∫ v, ‖v‖ ^ 2 * f v) = 3)
    (hi : Integrable (fun v => f v * log (f v / maxwellian v)))
    (hh : velocityEntropy f maxwellian ≤ H) : ∃ g, Part H f g := by
  let S := retained H f
  let q := ∫ v, S.indicator f v
  let g := fun v => S.indicator f v / q
  have hq : 1 / 2 ≤ q := retained_mass hf hc he hi hh
  have hp : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hg (v : Velocity) : g v ≤ 2 * f v := by
    unfold g
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv,div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hq (hf.pos v).le]
    · rw [indicator_of_notMem hv,zero_div]
      exact mul_nonneg zero_le_two (hf.pos v).le
  refine ⟨g,fun v => div_nonneg (indicator_nonneg (fun w _ => (hf.pos w).le) _) hp.le,
    ?_,?_,hg,?_⟩
  · unfold g
    rw [integral_div]
    exact div_self hp.ne'
  · intro v
    by_cases hv : v ∈ S
    · rw [majorant,envelope,indicator_of_mem hv.1]
      exact (hg v).trans ((mul_le_mul_of_nonneg_left hv.2 zero_le_two).trans (le_abs_self _))
    · rw [show g v = 0 by simp [g,indicator_of_notMem hv]]
      exact majorant_nonneg H v
  · intro φ hφ
    refine ((hφ.indicator (measurable_retained H hc)).div_const q).congr ?_
    filter_upwards with w
    by_cases hw : w ∈ retained H f
    · simp only [g,S,indicator_of_mem hw,mul_div_assoc]
    · simp [g,S,indicator_of_notMem hw]

end FengWangKac.EntropyCoercivity
