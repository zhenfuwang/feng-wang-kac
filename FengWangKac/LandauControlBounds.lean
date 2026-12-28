import FengWangKac.LandauAdmissible

/-! # Entropy and Fisher bounds fixed by the initial upper profile and score -/

noncomputable section
open MeasureTheory Real Set
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
variable {a : InitialBounds} {f : Velocity → ℝ} {K : ℝ}

theorem entropy_upper (h : InitialControl a f) :
    velocityEntropy f maxwellian ≤ log a.L₀ + log maxwellianScale + 3 / 2 := by
  have hi₀ := h.entropy_int a.gradient_pos
  have he : (∫ v, f v * log (f v)) ≤ log a.L₀ := by
    have hb : ∀ v, f v * log (f v) ≤ f v * log a.L₀ := fun v =>
      mul_le_mul_of_nonneg_left (log_le_log (h.pos v) ((le_abs_self _).trans (h.bounded v)))
        (h.nonneg _)
    exact (integral_mono hi₀ (h.integrable.mul_const _) hb).trans_eq
      (by rw [integral_mul_const,h.mass,one_mul])
  have h₂ : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
    Integrable.of_integral_ne_zero (h.energy.trans_ne (by norm_num))
  have hu : (fun v => f v * log (f v / maxwellian v)) =
      fun v => (f v * log (f v) + log maxwellianScale * f v) + (‖v‖ ^ 2 * f v) / 2 := by
    funext v
    rw [log_div (h.pos v).ne' (maxwellian_pos v).ne', log_maxwellian]
    ring
  have hi : Integrable (fun v => f v * log (f v) + log maxwellianScale * f v) :=
    hi₀.add (h.integrable.const_mul _)
  rw [velocityEntropy, hu, integral_add hi (h₂.div_const 2),
    integral_add hi₀ (h.integrable.const_mul _),
    integral_const_mul, integral_div, h.mass, h.energy, mul_one]
  exact add_le_add (add_le_add he le_rfl) le_rfl

theorem admissible_of_control (hi : InitialControl a f) (he : log a.L₀ ≤ a.H₀)
    (hI : 4*a.L₁^2 ≤ a.I₀) : Admissible a f :=
  ⟨hi,(entropy_upper hi).trans (add_le_add (add_le_add he le_rfl) le_rfl),
    (hi.toBasicData.fisher (score_continuous hi)).2.trans hI⟩

theorem admissible_adjusted (hi : InitialControl a f) :
    Admissible {a with H₀ := log a.L₀, I₀ := 4*a.L₁^2} f :=
  admissible_of_control ⟨hi.toBasicData,hi.lip⟩ le_rfl le_rfl

end Landau

end FengWangKac
