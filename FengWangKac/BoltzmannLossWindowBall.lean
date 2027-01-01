import FengWangKac.BoltzmannLossWindowRoot

/-! # High density excess from local mass and the square-root translation error -/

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

theorem mass_eq (f : Velocity → ℝ) (v : Velocity) (r : ℝ) :
    (∫ ξ in closedBall (0:Velocity) r, f (v-ξ)) = Morrey.mass v r f := by
  rw [Morrey.mass,← integral_sub_left_eq_self (Morrey.localPart v r f) volume v,
    ← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  have he : v-ξ ∈ closedBall v r ↔ ξ ∈ closedBall 0 r := by
    simp [mem_closedBall,dist_eq_norm]
  simp [Morrey.localPart,Set.indicator,he]

theorem point (hf : Density f) (r M : ℝ) (v : Velocity)
    (hm : Morrey.mass v r f ≤ volume.real (closedBall (0:Velocity) r)*(M/2)) :
    volume.real (closedBall (0:Velocity) r)*Superlevel.excess M f v ≤
      ∫ ξ in closedBall (0:Velocity) r, 2*squareGap f ξ v := by
  have h₁ : IntegrableOn (fun ξ => f (v-ξ)) (closedBall (0:Velocity) r) :=
    ((integrable_comp_sub_left _ v).mpr hf.integrable).integrableOn
  have h₂ : IntegrableOn (fun _ : Velocity => f v) (closedBall (0:Velocity) r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hh : IntegrableOn (fun ξ => 2*squareGap f ξ v) (closedBall (0:Velocity) r) := by
    apply Integrable.const_mul
    have hg : Measurable (fun ξ => squareGap f ξ v) := by
      have hf' := hf.measurable
      unfold squareGap amplitude
      fun_prop
    unfold IntegrableOn at h₁ h₂
    refine (h₁.add h₂).mono' hg.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    have h₀ : 0 ≤ squareGap f ξ v := sq_nonneg _
    rw [Real.norm_of_nonneg h₀]
    change squareGap f ξ v ≤ f (v-ξ)+f v
    unfold squareGap amplitude
    nlinarith only [sq_sqrt (hf.nonneg (v-ξ)),sq_sqrt (hf.nonneg v),
      mul_nonneg (sqrt_nonneg (f (v-ξ))) (sqrt_nonneg (f v))]
  rcases le_total (f v) M with hv|hv
  · rw [Superlevel.excess,max_eq_right (sub_nonpos.mpr hv),mul_zero]
    exact integral_nonneg fun _ => mul_nonneg zero_le_two (sq_nonneg _)
  have hd := integral_mono h₂ (hh.add (h₁.const_mul 2)) (fun ξ =>
    show f v ≤ 2*squareGap f ξ v + 2*f (v-ξ) by
      unfold squareGap amplitude
      nlinarith only [sq_sqrt (hf.nonneg (v-ξ)),sq_sqrt (hf.nonneg v),
        sq_nonneg (2*√(f (v-ξ))-√(f v))])
  simp only [Pi.add_apply] at hd
  rw [setIntegral_const,smul_eq_mul,integral_add hh (h₁.const_mul 2),
    integral_const_mul (2:ℝ) (fun ξ => f (v-ξ)),mass_eq] at hd
  rw [Superlevel.excess,max_eq_left (sub_nonneg.mpr hv)]
  linarith only [hd,hm]

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
