import FengWangKac.KacProcessCurve

/-! # Positive scaling and superposition for finite particle trajectories -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g h φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}

namespace Curve

theorem smul (h : Curve W F) (hc : 0 < c) :
    Curve (stretch W hc) (fun t V => c * F t V) := by
  refine ⟨fun t ht => (h.packet t ht).smul hc,?_⟩
  intro φ hφ hk t ht
  have he (ψ : Configuration N → ℝ) (s : ℝ) :
      (∫ V, ψ V * (c * F s V)) = c * ∫ V, ψ V * F s V := by
    simp_rw [mul_left_comm (ψ _) c,integral_const_mul]
  obtain ⟨hi,hw⟩ := h.test φ hφ hk t ht
  simp_rw [he]
  refine ⟨hi.const_mul c,?_⟩
  rw [intervalIntegral.integral_const_mul,hw,mul_add]

theorem add (h : Curve W F) (k : Curve W G) :
    Curve (stretch W zero_lt_two) (F+G) := by
  refine ⟨fun t ht => (h.packet t ht).add (k.packet t ht),?_⟩
  intro φ hφ hk t ht
  have he (ψ : Configuration N → ℝ) (hi : Integrable ψ W.law) (s : ℝ) (hs : 0 ≤ s) :
      (∫ V, ψ V * (F+G) s V) = (∫ V, ψ V * F s V) + ∫ V, ψ V * G s V := by
    simp only [Pi.add_apply,mul_add]
    exact integral_add ((h.packet s hs).integrate hi) ((k.packet s hs).integrate hi)
  have hc := he φ (W.test_integrable ⟨φ,hφ,hk⟩)
  have ha : (fun s => ∫ V, kacGenerator φ V * (F+G) s V) =ᵐ[volume.restrict (uIoc 0 t)]
      (fun s => (∫ V, kacGenerator φ V * F s V) + ∫ V, kacGenerator φ V * G s V) := by
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using
      he _ (W.generator_integrable ⟨φ,hφ,hk⟩) s hs.1.le
  obtain ⟨hi,hϕ⟩ := h.test φ hφ hk t ht
  obtain ⟨hj,hψ⟩ := k.test φ hφ hk t ht
  refine ⟨(hi.add hj).congr_ae ha.symm,?_⟩
  rw [hc t ht,hc 0 le_rfl,intervalIntegral.integral_congr_ae_restrict ha,
    intervalIntegral.integral_add hi hj,hϕ,hψ]
  ring

end Curve

end FengWangKac.KacProcess
