import FengWangKac.BoltzmannDensityGainScale

/-! # An integrated estimate uniform over all finite sums of levels -/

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

theorem clipped (hg : ContDiff ℝ 1 g) (hn : ∀ v, 0 ≤ g v)
    (h₀ : Integrable (fun v => g v^2)) (hM : 0 < M) (hm : Mass g ν₀ H) :
    Integrable (fun v => clip M g v^2) ∧ Mass (clip M g) ν₀ H := by
  have hi : Integrable (fun v => clip M g v^2) := by
    have hc := (clip_c1 hg M).continuous
    refine h₀.mono' (hc.pow 2).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact clip_square hM (hn _)
  refine ⟨hi,fun r hr v => ?_⟩
  have hh := hm r hr v
  rw [Morrey.mass,Morrey.localPart,integral_indicator measurableSet_closedBall] at hh ⊢
  exact (integral_mono hi.integrableOn h₀.integrableOn (fun w => clip_square hM (hn w))).trans hh

def layer (g : Velocity → ℝ) (κ : ℝ) (i : ℕ) (v : Velocity) :=
  ((4^i:ℝ)^2)^(2*κ)*excessAt (clip (4^i) g) ((4^i:ℝ)^2/2) v

theorem layer_nn (g : Velocity → ℝ) (κ : ℝ) (i : ℕ) (v : Velocity) :
    0 ≤ layer g κ i v := mul_nonneg (by positivity) (le_max_right _ _)

theorem sum (hg : ContDiff ℝ 1 g) (hn : ∀ v, 0 ≤ g v) (h₀ : Integrable (fun v => g v^2))
    (hI : Expected volume (energyDensity g) I) (hk : ∀ y, ‖deriv step y‖ ≤ K)
    (hκ : κ*(1-ν₀) = 1) (hH : 0 < H) (hm : Mass g ν₀ H) (n : ℕ) :
    Expected volume (fun v => ∑ i ∈ Finset.range n, layer g κ i v)
      (2*(4*H)^(2*κ)*(K^2*I)) := by
  let E (i : ℕ) := energyDensity (clip (4^i) g)
  have he (i) : Integrable (E i) := by
    have h := (clip_c1 hg (4^i)).continuous_fderiv le_rfl
    refine ((hI.scale (sq_nonneg K)).mono (h.norm.pow 2).measurable
      (fun v => sq_nonneg _) (energy (by positivity : 0 < (4:ℝ)^i) hg hk)).integrable
  have hj : (∑ i ∈ Finset.range n, ∫ v, E i v) ≤ K^2*I := by
    rw [← integral_finset_sum _ (fun i _ => he i)]
    have hi := hI.scale (sq_nonneg K)
    exact (integral_mono (integrable_finset_sum _ (fun i _ => he i))
      hi.integrable (separate hg hk n)).trans hi.le
  refine (Expected.sum (u := layer g κ)
    (b := fun i => 2*(4*H)^(2*κ)*(∫ v, E i v)) (Finset.range n) ?_).trans ?_
  · intro i _
    have hp : 0 < (4:ℝ)^i := by positivity
    obtain ⟨hi,ha⟩ := clipped hg hn h₀ hp hm
    exact scaled (clip_c1 hg _) hi ⟨he i,le_rfl⟩ hκ hH hp ha
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
