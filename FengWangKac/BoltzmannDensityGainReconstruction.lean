import FengWangKac.BoltzmannDensityGainLayers

/-! # Recovering the strong density power from the layer sum -/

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

def ceiling (n : ℕ) : ℝ := (2*4^n)^2

theorem recover (hκ : 0 < κ) (hn : 0 ≤ g v) (n : ℕ) :
    (min (g v^2) (ceiling n))^(2*κ+1) ≤
      (64:ℝ)^(2*κ+1)*(g v^2+2*(∑ i ∈ Finset.range n, layer g κ i v)) := by
  have h₀ (n : ℕ) : 0 ≤ ceiling n := sq_nonneg _
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]
    have hm : 0 ≤ min (g v^2) (ceiling 0) := le_min (sq_nonneg _) (h₀ _)
    have he : min (g v^2) (ceiling 0) ≤ 64 :=
      (min_le_right _ _).trans (by norm_num [ceiling])
    rw [Real.rpow_add_one' hm (by positivity)]
    exact mul_le_mul ((Real.rpow_le_rpow hm he (by positivity : 0 ≤ 2*κ)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))) (min_le_left _ _)
      hm (by positivity)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hm : 0 < (4:ℝ)^n := by positivity
    rcases le_total (g v) (2*4^n) with h|h
    · have hv : g v^2 ≤ ceiling n := pow_le_pow_left₀ hn h _
      apply le_trans _ (ih.trans ?_)
      · exact Real.rpow_le_rpow (le_min (sq_nonneg _) (h₀ _))
          ((min_le_left _ _).trans (le_min le_rfl hv)) (by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (layer_nn _ _ _ _))
          zero_le_two)) (by positivity)
    have he : 2*layer g κ n v = ((4^n:ℝ)^2)^(2*κ+1) := by
      rw [layer,excessAt,clip_exact hm h,max_eq_left (by linarith [sq_nonneg ((4:ℝ)^n)]),
        Real.rpow_add_one (by positivity)]
      ring
    have hp : min (g v^2) (ceiling (n+1)) ≤ 64*((4^n:ℝ)^2) :=
      (min_le_right _ _).trans_eq (by rw [ceiling,pow_succ]; ring)
    refine (Real.rpow_le_rpow (le_min (sq_nonneg _) (h₀ _)) hp (by positivity)).trans ?_
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _),← he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs := Finset.sum_nonneg (s := Finset.range n) (fun i _ => layer_nn g κ i v)
    linarith only [hs,sq_nonneg (g v)]

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
