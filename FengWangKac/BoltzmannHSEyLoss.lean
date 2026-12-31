import FengWangKac.BoltzmannHSEyOutside

/-! # Scaling the critical loss at the reciprocal peak height -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

theorem loss_split (h : Balance γ ν₀ 3) (hr : 0 < r) (hs : 0 < s)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ M)
    (hB : Expected volume (fun w => f w^3) B) (v : Velocity) :
    Continuation.loss γ f v ≤
      M*r^γ * (r^3 * (∫ z, kernel γ 3 z) +
        (M^3)⁻¹ * (∫ w in closedBall v s, f w^3)) +
      s⁻¹*s^γ * (s^3 * (∫ z, kernel γ 3 z) + s^3 * B) := by
  have hM := (hf.pos v).trans_le (hm v)
  have h₁ : Expected volume (fun z => localized f v s (v-z))
      (∫ w in closedBall v s, f w^3) := by
    refine ⟨(integrable_comp_sub_left _ v).mpr
      (hB.integrable.indicator measurableSet_closedBall),?_⟩
    rw [integral_sub_left_eq_self,localized,integral_indicator measurableSet_closedBall]
  have h₂ : Expected volume (fun z => f (v-z)^3) B := by
    refine ⟨(integrable_comp_sub_left _ v).mpr hB.integrable,?_⟩
    rw [integral_sub_left_eq_self (f := fun z => f z^3)]
    exact hB.le
  have hi := (((scaled_kernel h hr).add (h₁.scale
    (by positivity : 0 ≤ (M^3)⁻¹))).scale (by positivity : 0 ≤ M*r^γ)).add
    (((scaled_kernel h hs).add (h₂.scale (by positivity : 0 ≤ s^3))).scale
      (by positivity : 0 ≤ s⁻¹*s^γ))
  have hf' := hc.measurable
  exact (spinLaw_expected γ 0 (hf'.comp (measurable_const.sub measurable_id))
    (powerLaw_expected.mpr (hi.mono (by fun_prop)
      (fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.pos _).le)
      (split_loss h hr hs hf hm v)))).le

theorem scale_inner (he : γ + ν₀ = -2) (hd : 0 < d) (hM : 0 < M) (H δ : ℝ) :
    M*(d/M)^γ * ((d/M)^3 * H + (M^3)⁻¹ * δ) =
      M^ν₀ * (d^(3+γ) * H + d^γ * δ) := by
  rw [Real.div_rpow hd.le hM.le,Real.rpow_add hd,
    show ν₀ = -(2+γ) by linarith only [he],Real.rpow_neg hM.le,Real.rpow_add hM,Real.rpow_two,
    show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hp : 0 < M^γ := by positivity
  field_simp

theorem scale_outer (he : γ + ν₀ = -2) (hA : 0 < A) (hM : 0 < M) (H B : ℝ) :
    (A/M)⁻¹*(A/M)^γ * ((A/M)^3 * H + (A/M)^3 * B) =
      M^ν₀ * ((H+B)/A^ν₀) := by
  have hs := div_pos hA hM
  have hh : (A/M)^2 * (A/M)^γ = M^ν₀ / A^ν₀ := by
    rw [← Real.rpow_two,← Real.rpow_add hs,show 2+γ = -ν₀ by linarith only [he],
      Real.rpow_neg hs.le,Real.div_rpow hA.le hM.le,inv_div]
  calc
    _ = (A/M)^2 * (A/M)^γ * (H+B) := by field_simp
    _ = _ := by rw [hh]; ring

end FengWangKac.Boltzmann.Continuation.Critical
