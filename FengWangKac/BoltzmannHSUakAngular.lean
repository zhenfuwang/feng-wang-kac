import FengWangKac.BoltzmannHSUakMotion

/-! # The endpoint balance between angle and speed -/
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

variable {Z Φ : ℝ → ℝ}

open Fisher.LocalCap

def endpointCost (B I : ℝ) := motionCost B I + massCost B I + 3*unitCost (-2) B I

theorem endpoint_amplitude (hf : LogSlice f c C a A L)
    (hκ : κ ∈ Icc γ (-2)) (hα : α ∈ Ioo (0:ℝ) 1) (h₀ : -2-γ = α)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hg : Admissible g) (hs : FoldAngle s) :
    Expected ((spinLaw κ).prod volume) (fun p =>
      |Decay.spinChange f p.2 s p.1| * g p.2 ^ (2-α))
      (endpointCost B I * s ^ α) := by
  have hr : γ+(α-1) = -3 := by linarith
  have h₂ : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  have hl : α-1 ≤ 0 := sub_nonpos.mpr hα.2.le
  have h₁ : |s| ≤ π/2 := by rw [abs_of_pos hs.1]; exact hs.2
  have h₃ : Measurable (fun p : Spin × Velocity => |Decay.spinChange f p.2 s p.1|) :=
    (change_continuous hf continuous_snd continuous_const continuous_fst).abs.measurable
  have h₄ := weighted_expected hκ hl (h₃.mul (hg.meas.comp measurable_snd))
    (fun p => mul_nonneg (abs_nonneg _) (hg.nn _))
    (by rw [hr]; exact endpoint_variation hf hi hB hg h₁) (tested_variation hf h₂ hB hi hg h₁)
  have h₅ := weighted_expected hκ hl
    ((measurable_fst.fst.abs.mul h₃).mul ((hg.meas.comp measurable_snd).pow_const (2:ℕ)))
    (fun _ => by positivity)
    (by rw [hr]; exact endpoint_mass hf hi hB hg h₁) (mass_variation hf h₂ hB hi hg h₁)
  have hp := hs.1
  have he := ((h₄.scale (inv_nonneg.mpr hp.le)).add h₅).scale (Real.rpow_nonneg hp.le α)
  refine (he.trans (show _ ≤ endpointCost B I * s ^ α from le_of_eq ?_)).mono_ae
    (h₃.mul ((hg.meas.comp measurable_snd).pow_const _))
    (ae_of_all _ fun p => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hg.nn _) _)) ?_
  · rw [abs_of_pos hp,endpointCost]
    field_simp
    ring
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos κ)] with x hx
  exact dual_scalar hα (abs_pos.mpr (ne_of_gt hx)) hp (abs_nonneg _) (hg.nn _)


theorem sample_cost (hb : b.Folded) (hβ : Integrable (fun s : ℝ => s ^ α) (angleMeasure b))
    (hf : Measurable f)
    (h : ∀ g, Admissible g → ∀ s, FoldAngle s → Expected ((spinLaw κ).prod volume)
      (fun z => |Decay.spinChange f z.2 s z.1| * g z.2 ^ (2-α))
      (K * s ^ α)) :
    Tested (full b κ) f α (K * ∫ s, s ^ α ∂angleMeasure b) := by
  intro g hg
  let F (x : Event) := |difference f x| * g (before x).1 ^ (2-α)
  have hm : Measurable F := (difference_meas hf).abs.mul
    ((hg.meas.comp measurable_fst.fst).pow_const _)
  have hn (x : Event) : 0 ≤ F x := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hg.nn _) _)
  have hi (s : ℝ) (hs : FoldAngle s) : Expected ((spinLaw κ).prod volume)
      (fun z => F (eventAt z.2 s z.1)) (K*s^α) := by
    have hh := h g hg s hs
    have he : (fun z : Spin × Velocity => |Decay.spinChange f z.2 s z.1| * g z.2 ^ (2-α))
        =ᵐ[(spinLaw κ).prod volume] (fun z => F (eventAt z.2 s z.1)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos κ)] with z hz
      unfold F
      rw [difference_eq _ _ _ hz]
      rfl
    exact ⟨hh.integrable.congr he,(integral_congr_ae he.symm).trans_le hh.le⟩
  have hq : 0 ≤ᵐ[angleMeasure b] fun s => K*s^α :=
    (angleMeasure_range hb).mono fun s hs =>
      (integral_nonneg (μ := (spinLaw κ).prod volume)
        (fun z => hn (eventAt z.2 s z.1))).trans (hi s hs).le
  have hk : 0 ≤ K * ∫ s, s ^ α ∂angleMeasure b := by
    rw [← integral_const_mul]
    exact integral_nonneg_of_ae hq
  refine expected_extended hm hn hk ?_
  rw [law_spin _ _ hm.ennreal_ofReal,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hβ.const_mul _) hq]
  apply lintegral_mono_ae
  filter_upwards [angleMeasure_range hb] with s hs
  exact extended_expected (fun _ => hn _) (hi s hs)

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
