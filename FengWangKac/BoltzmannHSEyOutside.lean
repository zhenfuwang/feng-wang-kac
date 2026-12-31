import FengWangKac.BoltzmannHSEyFisher

/-! # Splitting the critical loss into local and exterior cubic terms -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

/-- Beyond the scaling radius, the normalized density may be larger
than one. Its linear contribution is still dominated by its cube. -/
theorem outside (h : Balance γ ν₀ 3) (hs : 0 < s) (hx : 0 < x) (hz : s ≤ ‖z‖) :
    ‖z‖^γ * x ≤ s⁻¹ * s^γ * (kernel γ 3 (s⁻¹ • z) + s^3 * x^3) := by
  rcases le_total x s⁻¹ with hl|hl
  · have hi := h.rescale hs hx hl z
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_inv_eq_mul,mul_pow,
      mul_comm (x^3)] at hi
    exact hi
  have hh : 1 ≤ x*s := (inv_le_iff_one_le_mul₀ hs).mp hl
  have hu := Real.rpow_le_rpow_of_nonpos hs hz h.soft.nonpos
  refine (mul_le_mul_of_nonneg_right hu hx.le).trans ?_
  refine le_trans (b := s⁻¹ * s^γ * (s^3 * x^3)) ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (kernel_nonneg _ _ _)) (by positivity))
  have h₁ : x ≤ x*(x*s)^2 := le_mul_of_one_le_right hx.le (one_le_pow₀ hh)
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ s^γ)).trans_eq (by field_simp)

def localized (f : Velocity → ℝ) (v : Velocity) (s : ℝ) :=
  (closedBall v s).indicator (fun w => f w^3)

theorem split_loss (h : Balance γ ν₀ 3) (hr : 0 < r) (hs : 0 < s)
    (hf : PositiveDensity f) (hm : ∀ w, f w ≤ M) (v z : Velocity) :
    ‖z‖^γ * f (v-z) ≤
      M*r^γ * (kernel γ 3 (r⁻¹ • z) + (M^3)⁻¹ * localized f v s (v-z)) +
        s⁻¹*s^γ * (kernel γ 3 (s⁻¹ • z) + s^3 * f (v-z)^3) := by
  have hp := hf.pos (v-z)
  have hM := hp.trans_le (hm _)
  rcases le_total ‖z‖ s with hz|hz
  · have hv : v-z ∈ closedBall v s := by
      rw [mem_closedBall,dist_comm,dist_eq_norm,sub_sub_cancel]
      exact hz
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity)
      (add_nonneg (kernel_nonneg _ _ _) (by positivity)))
    rw [localized,indicator_of_mem hv]
    have ht := h.rescale hr hp (hm _) z
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_pow,div_eq_inv_mul] at ht
    exact ht
  have hi : 0 ≤ localized f v s (v-z) :=
    indicator_nonneg (fun w _ => (pow_pos (hf.pos w) 3).le) _
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity)
    (add_nonneg (kernel_nonneg _ _ _) (by positivity))) (outside h hs hp hz)

end FengWangKac.Boltzmann.Continuation.Critical
