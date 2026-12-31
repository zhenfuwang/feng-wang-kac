import FengWangKac.BoltzmannHSEyPeaks

/-! # Upper drift at the critical peak scale -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

theorem cubic_loss (hγ : VerySoft γ) (hν : 0 < ν₀) (he : γ + ν₀ = -2)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ M)
    (hB : Expected volume (fun w => f w^3) B) (v : Velocity) :
    Continuation.loss γ f v ≤
      M^ν₀ * (2 * ((∫ z, kernel γ 3 z) + B)) := by
  have h : Balance γ ν₀ 3 := ⟨hγ,hν,by norm_num,by linarith only [he]⟩
  have hM := (hf.pos v).trans_le (hm _)
  have hr := div_pos zero_lt_one hM
  have hl := loss_split h hr hr hf hc hm hB v
  have hu := (setIntegral_le_integral (s := closedBall v (1/M)) hB.integrable
    (ae_of_all _ fun w => (pow_pos (hf.pos w) 3).le)).trans hB.le
  rw [scale_inner he zero_lt_one hM,scale_outer he zero_lt_one hM,← mul_add] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [Real.one_rpow,one_mul,div_one]
  linarith only [hu]

theorem peak_drift (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hf : LogSlice f c C a A L) (hm : ∀ w, f w ≤ f v) :
    softQ b γ f v ≤ 2*b.betaTwo * f v * Continuation.loss γ f v := by
  have hp := hf.density.pos v
  have hl : 0 ≤ loss γ f v := integral_nonneg (fun _ => (hf.density.pos _).le)
  obtain ⟨hi,hq⟩ := Spread.log_frame hf hb.folded hγ v
  have hx := angleMeasure_expected b
  have ha := integral_mono_ae hi (hx.integrable.const_mul (4*(f v*loss γ f v)))
    ((angleMeasure_range hb.folded).mono fun s hs =>
      (drift hγ hs hf.density hf.continuous hm).trans
        (sub_le_self _ (deficit_nonneg γ hf.density hm s)))
  rw [integral_const_mul] at ha
  rw [hq]
  linarith only [ha,mul_le_mul_of_nonneg_left hx.le
    (show 0 ≤ 4*(f v*loss γ f v) by positivity)]

theorem critical_drift (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (he : γ + ν₀ = -2) (B : ℝ) :
    ∃ P > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (fun w => f w^3) B →
      ∀ v, (∀ w, f w ≤ f v) → softQ b γ f v ≤ P * f v^ν₀ * f v := by
  let H := 2 * ((∫ z, kernel γ 3 z) + B)
  have hp := b.second_pos
  refine ⟨2*b.betaTwo * (1+|H|),by positivity,?_⟩
  intro c C a A L f hf hB v hm
  have hv := hf.density.pos v
  have hl := cubic_loss hγ hb.exponent.1 he hf.density hf.continuous hm hB v
  have hh : H ≤ 1+|H| := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  refine (peak_drift hγ hb hf hm).trans ((mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left hh (by positivity))) (by positivity)).trans_eq ?_)
  ring

end FengWangKac.Boltzmann.Continuation.Critical
