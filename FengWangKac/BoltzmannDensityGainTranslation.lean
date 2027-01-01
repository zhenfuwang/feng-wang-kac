import FengWangKac.BoltzmannDensityGainEnergy

/-! # One-scale translation control without mass normalization -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace DensityGain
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
open Fisher.LocalCap.Nested.Endpoint.Polynomial
variable {ξ : Velocity} {j₀ : ℕ} {g₀ : ℝ → ℝ} {g₁ : ℕ → Velocity → ℝ}
variable {p₁ p₂ Z₁ W₃ : ℝ}

def excessAt (g : Velocity → ℝ) (M : ℝ) (v : Velocity) := max (g v^2-M) 0

theorem point (hg : Continuous g) (r M : ℝ) (v : Velocity)
    (hm : Morrey.mass v r (fun w => g w^2) ≤ volume.real (closedBall (0:Velocity) r)*(M/2)) :
    volume.real (closedBall (0:Velocity) r)*excessAt g M v ≤
      ∫ ξ in closedBall (0:Velocity) r, 2*(g (v-ξ)-g v)^2 := by
  rcases le_total (g v^2) M with hv|hv
  · rw [excessAt,max_eq_right (sub_nonpos.mpr hv),mul_zero]
    exact integral_nonneg fun _ => mul_nonneg zero_le_two (sq_nonneg _)
  have h₁ : IntegrableOn (fun ξ => g (v-ξ)^2) (closedBall (0:Velocity) r) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have h₂ : IntegrableOn (fun _ : Velocity => g v^2) (closedBall (0:Velocity) r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hh : IntegrableOn (fun ξ => 2*(g (v-ξ)-g v)^2) (closedBall (0:Velocity) r) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  have hd := integral_mono h₂ (hh.add (h₁.const_mul 2)) (fun ξ =>
    show g v^2 ≤ 2*(g (v-ξ)-g v)^2 + 2*g (v-ξ)^2 by
      nlinarith only [sq_nonneg (2*g (v-ξ)-g v)])
  simp only [Pi.add_apply] at hd
  rw [setIntegral_const,smul_eq_mul,integral_add hh (h₁.const_mul 2),
    integral_const_mul (2:ℝ) (fun ξ => g (v-ξ)^2),LossWindow.mass_eq (fun w => g w^2)] at hd
  rw [excessAt,max_eq_left (sub_nonneg.mpr hv)]
  linarith only [hd,hm]

theorem translation (hg : ContDiff ℝ 1 g) (hh : Integrable (fun v => g v^2))
    (hi : Expected volume (energyDensity g) I) (ξ : Velocity) :
    Expected volume (fun v => (g (v-ξ)-g v)^2) (‖ξ‖^2*I) := by
  have hc := hg.continuous
  refine ⟨?_,LossWindow.translate hg hi ξ⟩
  refine (((hh.comp_sub_right ξ).add hh).const_mul 2).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with v
  change ‖(g (v-ξ)-g v)^2‖ ≤ 2*(g (v-ξ)^2+g v^2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  linarith only [sq_nonneg (g (v-ξ)+g v)]

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
