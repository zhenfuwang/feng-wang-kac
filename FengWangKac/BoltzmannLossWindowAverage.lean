import FengWangKac.BoltzmannLossWindowBall

/-! # An excess estimate from small ball masses at one radius -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)

theorem estimate (hl : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 < r)
    (hm : ∀ v, Morrey.mass v r (u t) ≤ π*4/3*r^3*(M/2)) :
    tail M (u t) ≤ 2*(r^2*(Fisher.information f/4)) := by
  let V := volume.real (closedBall (0:Velocity) r)
  have hv : V = π*4/3*r^3 := volume_velocity_ball 0 hr.le
  have hp : 0 < V := by rw [hv]; positivity
  have hi := Fisher.Weighted.information_nonnegative f
  have hf := hl.density _ ht
  have he : Expected (volume.restrict (closedBall (0:Velocity) r))
      (fun ξ => 2*(‖ξ‖^2*(Fisher.information f/4))) (V*(2*(r^2*(Fisher.information f/4)))) := by
    have hu : IntegrableOn (fun _ => 2*(r^2*(Fisher.information f/4))) (closedBall (0:Velocity) r) :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hj : IntegrableOn (fun ξ => 2*(‖ξ‖^2*(Fisher.information f/4))) (closedBall (0:Velocity) r) :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
    refine ⟨hj,(integral_mono_ae hj hu ?_).trans_eq (by rw [setIntegral_const,smul_eq_mul])⟩
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
    have hh : ‖ξ‖ ≤ r := by simpa [mem_closedBall] using hξ
    gcongr
  have hh := Relaxation.average_bound
    (P := fun ξ v => 2*squareGap (u t) ξ v)
    (f := fun v => V*Superlevel.excess M (u t) v)
    (measurable_const.mul (square_meas hf.measurable))
    (fun _ _ => mul_nonneg zero_le_two (sq_nonneg _))
    (fun ξ => (root_limit hl ht ξ).scale zero_le_two) he
    (fun v => mul_nonneg hp.le (excess_nn _ _ v))
    (fun v => point hf r M v (by rw [← hv] at hm; exact hm v))
  rw [integral_const_mul] at hh
  exact le_of_mul_le_mul_left hh hp

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
