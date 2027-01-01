import FengWangKac.BoltzmannLossWindowShift

/-! # Translation estimates at rough times by lower semicontinuity -/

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

def squareGap (f : Velocity → ℝ) (ξ v : Velocity) :=
  (amplitude f (v-ξ)-amplitude f v)^2

theorem square_meas (hf : Measurable f) :
    Measurable (Function.uncurry (squareGap f)) := by
  unfold Function.uncurry squareGap amplitude
  fun_prop

theorem translation (hf : LogSlice f c C a A L) (hI : Fisher.information f ≤ I)
    (ξ : Velocity) : Expected volume (squareGap f ξ) (‖ξ‖^2*(I/4)) := by
  have he : Expected volume (energyDensity (amplitude f)) (I/4) :=
    ⟨amplitude_energy_int hf,by unfold Fisher.information at hI; linarith⟩
  refine ⟨?_,translate (amplitude_c1 hf) he ξ⟩
  have hm : Measurable (squareGap f ξ) := by
    have h := hf.continuous.measurable
    unfold squareGap amplitude
    fun_prop
  refine ((hf.density.integrable.comp_sub_right ξ).add hf.density.integrable).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have h₀ : 0 ≤ squareGap f ξ v := sq_nonneg _
  rw [Real.norm_of_nonneg h₀]
  change squareGap f ξ v ≤ f (v-ξ)+f v
  unfold squareGap amplitude
  nlinarith only [sq_sqrt (hf.density.pos (v-ξ)).le,sq_sqrt (hf.density.pos v).le,
    mul_nonneg (sqrt_nonneg (f (v-ξ))) (sqrt_nonneg (f v))]

theorem root_limit (hl : S.Limit φ u) (ht : 0 ≤ t) (ξ : Velocity) :
    Expected volume (squareGap (u t) ξ) (‖ξ‖^2*(Fisher.information f/4)) := by
  refine expected_limit (V := fun n => squareGap (S.path (φ n) t) ξ) (fun n => ?_)
    (fun _ _ => sq_nonneg _) ?_
  · obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
    exact translation hs (S.information _ ht) ξ
  have hp := hl.pointwise t ht
  filter_upwards [hp,(measurePreserving_add_right volume (-ξ)).quasiMeasurePreserving.ae hp]
    with v hv hw
  simp only [← sub_eq_add_neg] at hw
  exact (hw.sqrt.sub hv.sqrt).pow 2

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
