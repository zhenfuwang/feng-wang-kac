import FengWangKac.KacProcessDiffusion

/-! # Balances for increments and the uniform rate estimate -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {s t c B C : ℝ} {u v u' v' H : Ω → ℝ} {d e : ℝ → Ω → ℝ}
variable {A : Set Ω}

namespace Balance

theorem increment (h : Balance Q s t u v d) (hst : s ≤ t)
    (hv : ∀ x, v x - u x = v' x) (he : ∀ r x, d r x = e r x) :
    Balance Q s t (fun _ => 0) v' e := by
  have hi : Balance Q s t (fun _ => 0) (fun x => v x - u x) d := by
    refine ⟨integrable_zero _ _ _,h.final.sub h.initial,h.rate,h.time,?_⟩
    rw [integral_sub h.final h.initial,integral_zero,h.eq]
    ring
  exact hi.congr hst EventuallyEq.rfl (ae_of_all _ hv) (fun r _ => ae_of_all _ (he r))

theorem estimate (h : Balance Q s t (fun _ => 0) v d) (hst : s ≤ t)
    (hb : ∀ r ∈ Icc s t, (∫ x, d r x ∂Q) ≤ C) : (∫ x, v x ∂Q) ≤ (t-s)*C := by
  rw [h.eq,integral_zero,zero_add]
  refine (intervalIntegral.integral_mono_on hst h.time
    (intervalIntegrable_const (c := C)) hb).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]

end Balance

end FengWangKac.KacProcess
