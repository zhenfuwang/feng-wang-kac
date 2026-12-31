import FengWangKac.BoltzmannSuperlevelVelocity

/-! # Damping of the integrated excess on a whole band of angles -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

theorem sample_expected (hf : Density f)
    (hh : Expected (full b γ).law (leak M f) B) :
    Expected ((angleMeasure b).prod ((spinLaw γ).prod volume))
      (Function.uncurry (sample M f)) B := by
  have hm := leak_meas hf M
  have hn := leak_nn hf M
  have hs : Measurable (Function.uncurry (sample M f)) :=
    (hm.comp sample_measurable).comp
      ((measurable_snd.snd.prodMk measurable_fst).prodMk measurable_snd.fst)
  refine expected_extended hs (fun _ => hn _) ((integral_nonneg hn).trans hh.le) ?_
  have he := extended_expected hn hh
  rw [law_spin _ _ hm.ennreal_ofReal] at he
  rw [lintegral_prod _ hs.ennreal_ofReal.aemeasurable]
  exact he

theorem Control.band_lower (h : Control f γ R K) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hM : 0 < M) (hr : 0 < r) (hr' : 2*r ≤ π/2) (ht : 256*R*size M f ≤ r^3)
    (hU : 1 ≤ U) (hw : Expected volume (Relaxation.weight p f) B)
    (hF : Expected (full b γ).law (leak M f) H₀) (hY : 0 < Y)
    (hy : Y + (U^p)⁻¹*B ≤ tail M f) :
    bandCost l 1 ν₀ * (r⁻¹)^ν₀ * Y ≤ 2 * retention R U * H₀ := by
  have hs := sample_expected h.density hF
  have hi : Integrable (dispersed γ M f) (angleMeasure b) := hs.integrable.integral_prod_left
  have he : (∫ s, dispersed γ M f s ∂angleMeasure b) ≤ H₀ :=
    (integral_prod _ hs.integrable).symm.trans_le hs.le
  have h₁ : 1/r⁻¹ = r := by simp
  obtain ⟨hk,h₂⟩ := peak_band hb zero_lt_one (inv_pos.mpr hr) (by rwa [h₁])
  rw [h₁] at h₂ hk
  have hj : Integrable ((band r).indicator (fun _ => Y)) (angleMeasure b) :=
    (integrableOn_const hk).integrable_indicator measurableSet_Ioc
  have hc := retention_pos h.radius hU
  have hh : ((band r).indicator (fun _ => Y)) ≤ᵐ[angleMeasure b]
      (fun s => 2 * retention R U * dispersed γ M f s) := by
    filter_upwards [hs.integrable.prod_right_ae] with s hs'
    by_cases hx : s ∈ band r
    · rw [indicator_of_mem hx]
      have hu := h.dispersion hM (show FoldAngle s from ⟨hr.trans hx.1,hx.2.trans hr'⟩)
        hr hx.1.le ht hU hw hs'
      exact le_of_add_le_add_right (hy.trans hu)
    rw [indicator_of_notMem hx]
    exact mul_nonneg (by positivity) (dispersed_nn h.density _ _ _)
  have h₃ := integral_mono_ae hj (hi.const_mul _) hh
  rw [integral_indicator (show MeasurableSet (band r) from measurableSet_Ioc),setIntegral_const,smul_eq_mul,integral_const_mul] at h₃
  exact ((mul_le_mul_of_nonneg_right h₂ hY.le).trans h₃).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
