import FengWangKac.BoltzmannHSLmCompareLimit

/-! # Convergence of moving test integrals from a common second moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {Q P : E → ℝ}
variable {V H : ℕ → E → ℝ} {F : E → ℝ}

theorem scaled_young (hε : 0 < ε) (x : ℝ) : |x| ≤ 1/ε + ε*x^2 := by
  rw [← mul_le_mul_iff_right₀ hε,mul_add,mul_one_div_cancel hε.ne']
  have hh := sq_nonneg (ε*|x| - 1/2)
  rw [sub_sq,mul_pow,sq_abs] at hh
  linarith only [hh]

theorem integrable_test (hp : Measurable P) (hq : Integrable Q μ)
    (hn : ∀ x, 0 ≤ Q x) (hh : Integrable (fun x => P x ^ 2 * Q x) μ) :
    Integrable (fun x => P x * Q x) μ := by
  refine (hq.add'' hh).mono'
    (hp.aestronglyMeasurable.mul hq.aestronglyMeasurable) (ae_of_all _ (fun x => ?_))
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hn x),← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using scaled_young one_pos (P x)) (hn x)

theorem cost_test (hp : Measurable P) (hq : Integrable Q μ)
    (hn : ∀ x, 0 ≤ Q x) (hh : Expected μ (fun x => P x ^ 2 * Q x) K) :
    ‖∫ x, P x * Q x ∂μ‖ ≤ (∫ x, Q x ∂μ) + K := by
  have hi := integrable_test hp hq hn hh.integrable
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm
    (hq.add'' hh.integrable) (fun x => ?_)).trans ?_)
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hn x),← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using scaled_young one_pos (P x)) (hn x)
  rw [integral_add hq hh.integrable]
  exact add_le_add le_rfl hh.le

theorem test_limit (hi : ∀ n, Integrable (V n) μ)
    (hn : ∀ n x, 0 ≤ V n x) (hm : ∀ n, (∫ x, V n x ∂μ) = M)
    (hq : Integrable Q μ) (he : (∫ x, Q x ∂μ) = M)
    (hv : ∀ᵐ x ∂μ, Tendsto (fun n => V n x) atTop (𝓝 (Q x)))
    (hh : ∀ n, Measurable (H n))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (F x)))
    (hk : ∀ n, Expected μ (fun x => H n x ^ 2 * V n x) K) :
    Integrable (fun x => F x * Q x) μ ∧
    Tendsto (fun n => ∫ x, H n x * V n x ∂μ) atTop (𝓝 (∫ x, F x * Q x ∂μ)) := by
  suffices h : Transfer μ V (fun n x => H n x ^ 2 * V n x) (fun n x => H n x * V n x)
      Q (fun x => F x ^ 2 * Q x) (fun x => F x * Q x) M K from
    ⟨h.integrable,h.integral_limit⟩
  refine ⟨hi,hm,hk,fun n x => mul_nonneg (sq_nonneg _) (hn n x),
    fun n => integrable_test (hh n) (hi n) (hn n) (hk n).integrable,?_,?_,hq,he⟩
  · intro ε hε
    refine ⟨1/ε,fun n x => ?_⟩
    rw [abs_mul,abs_of_nonneg (hn n x),← mul_assoc ε,← add_mul]
    exact mul_le_mul_of_nonneg_right (scaled_young hε _) (hn n x)
  filter_upwards [hv,ht] with x hx hy
  exact ⟨hx,(hy.pow 2).mul hx,hy.mul hx⟩

end Continuation.Viscosity
end FengWangKac.Boltzmann
