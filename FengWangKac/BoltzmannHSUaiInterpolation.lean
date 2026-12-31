import FengWangKac.BoltzmannHSUaiRate

/-! # Sharp subendpoint exponents for the spin representation -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

theorem dual_scalar (hα : α ∈ Ioo (0:ℝ) 1) (hr : 0 < r₀) (hs : 0 < s)
    (hx : 0 ≤ x) (hz : 0 ≤ z) :
    x*z^(2-α) ≤ s^α * (s⁻¹ * (r₀^(α-1)*(x*z)) + r₀^(α-1)*(r₀*x*z^2)) := by
  rcases hz.eq_or_lt with he|hz
  · rw [← he,Real.zero_rpow (show (2:ℝ)-α ≠ 0 by linarith [hα.2]),mul_zero]
    positivity
  have hh : (r₀*s*z)^(1-α) ≤ 1+r₀*s*z := by
    rcases le_total (r₀*s*z) 1 with h|h
    · exact (Real.rpow_le_one (by positivity) h (by linarith [hα.2])).trans
        (le_add_of_nonneg_right (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le h (show 1-α ≤ 1 by linarith [hα.1])).trans
      (by rw [Real.rpow_one]; linarith)
  have h₁ : r₀^(α-1)*r₀^(1-α) = 1 := by
    rw [← Real.rpow_add hr,show α-1+(1-α)=0 by ring,Real.rpow_zero]
  have h₂ : s^α*s^(1-α) = s := by
    rw [← Real.rpow_add hs,show α+(1-α)=1 by ring,Real.rpow_one]
  have he : z*z^(1-α) = z^(2-α) := by
    rw [show 2-α = 1+(1-α) by ring,Real.rpow_add hz,Real.rpow_one]
  calc
    _ = s^α * (s⁻¹ * (r₀^(α-1)*(x*z))) * (r₀*s*z)^(1-α) := by
      rw [Real.mul_rpow (by positivity) hz.le, Real.mul_rpow hr.le hs.le]
      trans (s^α*s^(1-α))*s⁻¹ * (r₀^(α-1)*r₀^(1-α)) * x * (z*z^(1-α))
      · rw [he,h₁,h₂,mul_inv_cancel₀ hs.ne',one_mul,one_mul]
      ring
    _ ≤ s^α * (s⁻¹ * (r₀^(α-1)*(x*z))) * (1+r₀*s*z) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by field_simp

def rateCost (γ α B I : ℝ) :=
  3 * (unitCost (γ+(α-1)) B I + unitCost (-2) B I)

theorem amplitude_bound (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hκ : κ ∈ Icc γ (-2)) (hα : α ∈ Ioo (0:ℝ) 1) (h₀ : -2-γ < α)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hg : Admissible g) (hs : FoldAngle s) :
    Expected ((spinLaw κ).prod volume) (fun p =>
      |Decay.spinChange f p.2 s p.1| * g p.2 ^ (2-α))
      (rateCost γ α B I * s ^ α) := by
  have hr : VerySoft (γ+(α-1)) := ⟨by linarith,by linarith [hγ.2,hα.2]⟩
  have h₂ : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  have hl : α-1 ≤ 0 := sub_nonpos.mpr hα.2.le
  have h₁ : |s| ≤ π/2 := by rw [abs_of_pos hs.1]; exact hs.2
  have h₃ : Measurable (fun p : Spin × Velocity => |Decay.spinChange f p.2 s p.1|) :=
    (change_continuous hf continuous_snd continuous_const continuous_fst).abs.measurable
  have h₄ := weighted_expected hκ hl (h₃.mul (hg.meas.comp measurable_snd))
    (fun p => mul_nonneg (abs_nonneg _) (hg.nn _))
    (tested_variation hf hr hB hi hg h₁) (tested_variation hf h₂ hB hi hg h₁)
  have h₅ := weighted_expected hκ hl
    ((measurable_fst.fst.abs.mul h₃).mul ((hg.meas.comp measurable_snd).pow_const (2:ℕ)))
    (fun _ => by positivity)
    (mass_variation hf hr hB hi hg h₁) (mass_variation hf h₂ hB hi hg h₁)
  have hp := hs.1
  have he := ((h₄.scale (inv_nonneg.mpr hp.le)).add h₅).scale (Real.rpow_nonneg hp.le α)
  refine (he.trans (show _ ≤ rateCost γ α B I * s ^ α from le_of_eq ?_)).mono_ae
    (h₃.mul ((hg.meas.comp measurable_snd).pow_const _))
    (ae_of_all _ fun p => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hg.nn _) _)) ?_
  · rw [abs_of_pos hp,rateCost]
    field_simp
    ring
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos κ)] with x hx
  exact dual_scalar hα (abs_pos.mpr (ne_of_gt hx)) hp (abs_nonneg _) (hg.nn _)

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
