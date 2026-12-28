import FengWangKac.KacProcessDensity

/-! # The master equation at arbitrary finite mass -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g h φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}

structure Curve (W : RadialWeight N) (F : ℝ → Configuration N → ℝ) : Prop where
  packet : ∀ t, 0 ≤ t → Packet W (F t)
  test : ∀ φ : Configuration N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable (fun s => ∫ V, kacGenerator φ V * F s V) volume 0 t ∧
      (∫ V, φ V * F t V) = (∫ V, φ V * F 0 V) +
        ∫ s in (0 : ℝ)..t, ∫ V, kacGenerator φ V * F s V

namespace Curve

theorem mass (h : Curve W F) (ht : 0 ≤ t) : (∫ V, F t V) = ∫ V, F 0 V := by
  refine integral_eq_of_compact_energy (h.packet t ht).int (h.packet 0 le_rfl).int ?_
  intro ψ hψ hk
  have he := (h.test (ψ ∘ energy) (hψ.comp contDiff_energy)
    (hasCompactSupport_comp_energy hk) t ht).2
  simpa [kacGenerator_comp_energy (hψ.differentiable (by simp))] using he

theorem weak (h : Curve W F) (hm : (∫ V, F 0 V) = 1) : IsWeakKacSolution F := by
  refine ⟨fun t ht => (h.packet t ht).pos,fun t ht => (h.mass ht).trans hm,
    fun φ hφ hk t ht => ⟨?_,h.test φ hφ hk t ht⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (h.packet s hs.1).integrate (W.generator_integrable ⟨φ,hφ,hk⟩)

theorem shift (h : Curve W F) (hs : 0 ≤ s) : Curve W (fun r => F (s+r)) := by
  refine ⟨fun r hr => h.packet _ (add_nonneg hs hr),?_⟩
  intro φ hφ hk t ht
  let g := fun r => ∫ V, kacGenerator φ V * F r V
  obtain ⟨hi,he⟩ := h.test φ hφ hk (s+t) (add_nonneg hs ht)
  obtain ⟨hi₀,he₀⟩ := h.test φ hφ hk s hs
  constructor
  · have hst : IntervalIntegrable g volume s (s+t) := hi₀.symm.trans hi
    simpa only [sub_self,add_sub_cancel_left] using hst.comp_add_left s
  · change (∫ V, φ V * F (s+t) V) =
      (∫ V, φ V * F (s+0) V) + ∫ r in (0:ℝ)..t, g (s+r)
    rw [intervalIntegral.integral_comp_add_left,add_zero,he,he₀,
      ← intervalIntegral.integral_interval_sub_left hi hi₀]
    ring

end Curve

end FengWangKac.KacProcess
