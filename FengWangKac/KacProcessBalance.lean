import FengWangKac.KacProcessEvent

/-! # Linear operations on integrated martingale identities -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {s t c B C : ℝ} {u v u' v' H : Ω → ℝ} {d e : ℝ → Ω → ℝ}
variable {A : Set Ω}

structure Balance (Q : Measure Ω) (s t : ℝ) (u v : Ω → ℝ) (d : ℝ → Ω → ℝ) : Prop where
  initial : Integrable u Q
  final : Integrable v Q
  rate : ∀ r ∈ Icc s t, Integrable (d r) Q
  time : IntervalIntegrable (fun r => ∫ x, d r x ∂Q) volume s t
  eq : (∫ x, v x ∂Q) = (∫ x, u x ∂Q) + ∫ r in s..t, ∫ x, d r x ∂Q

namespace Balance

theorem add (h : Balance Q s t u v d) (k : Balance Q s t u' v' e) (hst : s ≤ t) :
    Balance Q s t (fun x => u x + u' x) (fun x => v x + v' x)
      (fun r x => d r x + e r x) := by
  have he : (fun r => ∫ x, d r x + e r x ∂Q) =ᵐ[volume.restrict (uIoc s t)]
      (fun r => (∫ x, d r x ∂Q) + ∫ x, e r x ∂Q) := by
    rw [uIoc_of_le hst]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact integral_add (h.rate _ (Ioc_subset_Icc_self hr)) (k.rate _ (Ioc_subset_Icc_self hr))
  refine ⟨h.initial.add k.initial,h.final.add k.final,fun r hr => (h.rate r hr).add (k.rate r hr),
    (h.time.add k.time).congr_ae he.symm,?_⟩
  rw [integral_add h.initial k.initial,integral_add h.final k.final,h.eq,k.eq,
    intervalIntegral.integral_congr_ae_restrict he,intervalIntegral.integral_add h.time k.time]
  ring

theorem mul (h : Balance Q s t u v d) (c : ℝ) :
    Balance Q s t (fun x => u x * c) (fun x => v x * c) (fun r x => d r x * c) := by
  refine ⟨h.initial.mul_const _,h.final.mul_const _,fun r hr => (h.rate r hr).mul_const _,?_,?_⟩
  · simp_rw [integral_mul_const]
    exact h.time.mul_const c
  · simp_rw [integral_mul_const]
    rw [intervalIntegral.integral_mul_const,h.eq,add_mul]

theorem restrict (h : Balance (Q.restrict A) s t u v d) (ha : MeasurableSet A) :
    Balance Q s t (A.indicator u) (A.indicator v) (fun r => A.indicator (d r)) := by
  refine ⟨(integrable_indicator_iff ha).mpr h.initial,(integrable_indicator_iff ha).mpr h.final,
    fun r hr => (integrable_indicator_iff ha).mpr (h.rate r hr),?_,?_⟩
  · simp_rw [integral_indicator ha]
    exact h.time
  · simp_rw [integral_indicator ha]
    exact h.eq

end Balance

end FengWangKac.KacProcess
