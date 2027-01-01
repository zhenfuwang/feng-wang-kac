import FengWangKac.BoltzmannLossWindowEndpoint
import FengWangKac.BoltzmannRelaxationTranslation

/-! # Fisher control of the squared translation distance between square roots -/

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

variable {ξ : Velocity}

theorem square (h₁ : Continuous F₁) :
    (∫ t in Ioc (0:ℝ) 1, F₁ t)^2 ≤ ∫ t in Ioc (0:ℝ) 1, F₁ t^2 := by
  let m := ∫ t in Ioc (0:ℝ) 1, F₁ t
  have hh (g : ℝ → ℝ) (h : Continuous g) : IntegrableOn g (Ioc (0:ℝ) 1) :=
    (h.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have he : (∫ t in Ioc (0:ℝ) 1, 2*m*F₁ t) ≤
      ∫ t in Ioc (0:ℝ) 1, F₁ t^2 + m^2 := by
    exact integral_mono (hh _ (by fun_prop)) (hh _ (by fun_prop)) fun t =>
      by dsimp; nlinarith only [sq_nonneg (F₁ t-m)]
  rw [integral_add (hh _ (by fun_prop)) (integrable_const _),integral_const_mul,
    setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,smul_eq_mul,sub_zero,one_mul] at he
  unfold m at he
  linarith only [he]

theorem translate_square (hc : ContDiff ℝ 1 f) (v ξ : Velocity) :
    (f (v-ξ)-f v)^2 ≤ ∫ s in Ioc (0:ℝ) 1, ‖ξ‖^2 * energyDensity f (v-s • ξ) := by
  have ht := Relaxation.translate_point hc v ξ
  have he := hc.continuous_fderiv le_rfl
  have hg := square (F₁ := fun s : ℝ => ‖ξ‖ * ‖fderiv ℝ f (v-s • ξ)‖) (by fun_prop)
  simp only [mul_pow] at hg
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans hg

theorem translate (hc : ContDiff ℝ 1 f) (hg : Expected volume (energyDensity f) B)
    (ξ : Velocity) : (∫ v, (f (v-ξ)-f v)^2) ≤ ‖ξ‖^2*B := by
  have hh := hc.continuous_fderiv le_rfl
  refine Relaxation.average_bound (π₀ := volume.restrict (Ioc (0:ℝ) 1))
    (P := fun s v => ‖ξ‖^2 * energyDensity f (v-s • ξ)) (Q := fun _ => ‖ξ‖^2 * B)
    (Continuous.measurable (by unfold Function.uncurry energyDensity; fun_prop))
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun s => ?_)
    ⟨integrable_const _,?_⟩ (fun _ => sq_nonneg _) (fun v => translate_square hc v ξ)
  · refine ⟨(hg.integrable.comp_sub_right (s • ξ)).const_mul _,?_⟩
    rw [integral_const_mul,integral_sub_right_eq_self (f := energyDensity f) (s • ξ)]
    exact mul_le_mul_of_nonneg_left hg.le (sq_nonneg _)
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_mul]

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
