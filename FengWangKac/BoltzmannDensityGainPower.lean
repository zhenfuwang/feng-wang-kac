import FengWangKac.BoltzmannDensityGainReconstruction

/-! # Strong endpoint interpolation between square-root energy and ball mass -/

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

/-- No logarithmic loss at the interpolation exponent. -/
theorem power (hg : ContDiff ℝ 1 g) (hn : ∀ v, 0 ≤ g v)
    (h₀ : Expected volume (fun v => g v^2) B)
    (hI : Expected volume (energyDensity g) I) (hk : ∀ y, ‖deriv step y‖ ≤ K)
    (hp : 0 < κ) (hκ : κ*(1-ν₀) = 1) (hH : 0 < H) (hm : Mass g ν₀ H) :
    Expected volume (fun v => (g v^2)^(2*κ+1))
      ((64:ℝ)^(2*κ+1)*(B+2*(2*(4*H)^(2*κ)*(K^2*I)))) := by
  let F := fun (n : ℕ) (v : Velocity) => (min (g v^2) (ceiling n))^(2*κ+1)
  have hh (n v) : 0 ≤ F n v :=
    Real.rpow_nonneg (le_min (sq_nonneg _) (sq_nonneg _)) _
  refine expected_limit (V := F) (fun n => ?_) hh (ae_of_all _ fun v => ?_)
  · have h := sum hg hn h₀.integrable hI hk hκ hH hm n
    refine ((h₀.add (h.scale zero_le_two)).scale (by positivity)).mono ?_
      (hh n) (fun v => recover hp (hn v) n)
    have hc := hg.continuous
    unfold F
    fun_prop
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).eventually
    (eventually_ge_atTop (g v))] with n h
  have hv : g v^2 ≤ ceiling n := pow_le_pow_left₀ (hn v)
    (by linarith only [h,show (0:ℝ) < 4^n by positivity] : g v ≤ 2*4^n) 2
  exact congrArg (fun x : ℝ => x^(2*κ+1)) (min_eq_left hv).symm

end DensityGain
end FengWangKac.Boltzmann.Continuation.Viscosity
