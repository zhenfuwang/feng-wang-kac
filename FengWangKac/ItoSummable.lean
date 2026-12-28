import FengWangKac.ItoCutFamily

/-! # Almost sure summability and domination by one integrable function -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}

theorem summable_control {f : ℕ → Ω → ℝ}
    (hi : ∀ n, Integrable (f n) Q) (hp : ∀ n x, 0 ≤ f n x)
    (hs : Summable (fun n => ∫ x, f n x ∂Q)) :
    ∃ g : Ω → ℝ, Integrable g Q ∧ ∀ᵐ x ∂Q,
      Summable (fun n => f n x) ∧ ∀ n, f n x ≤ g x := by
  let u := fun n x => ENNReal.ofReal (f n x)
  have hm (n : ℕ) : AEMeasurable (u n) Q := (hi n).aemeasurable.ennreal_ofReal
  have ht := AEMeasurable.ennreal_tsum hm
  have he : (∫⁻ x, ∑' n, u n x ∂Q) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have hf (n) : (∫⁻ x, u n x ∂Q) = ENNReal.ofReal (∫ x, f n x ∂Q) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hp n))).symm
    simp_rw [hf]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hp n)) hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨_,integrable_toReal_of_lintegral_ne_top ht he,?_⟩
  filter_upwards [ae_lt_top' ht he] with x hx
  have hf (n : ℕ) : (u n x).toReal = f n x := ENNReal.toReal_ofReal (hp n x)
  constructor
  · simpa only [hf] using ENNReal.summable_toReal hx.ne
  intro n
  rw [← hf n]
  exact ENNReal.toReal_mono hx.ne (ENNReal.summable.le_tsum n (fun _ _ => zero_le _))

end FengWangKac.Ito
