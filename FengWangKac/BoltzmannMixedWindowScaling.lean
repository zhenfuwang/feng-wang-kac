import FengWangKac.BoltzmannMixedWindowDistribution

/-! # The endpoint exponent for every intermediate distribution test -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MixedWindow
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
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}

def weight (γ P q₁ : ℝ) := 3*P*(1-q₁*index γ)
def amount (γ δ q₁ η : ℝ) := η*δ^(1-q₁*index γ)/2

theorem weight_nonnegative (hP : 0 < P) (hstop : q₁*index γ ≤ 1) :
    0 ≤ weight γ P q₁ :=
  mul_nonneg (by positivity) (sub_nonneg.mpr hstop)

theorem amount_pos (γ q₁ : ℝ) (hδ : 0 < δ) (hη : 0 < η) : 0 < amount γ δ q₁ η := by
  unfold amount
  positivity

theorem speed_weight (hδ : 0 < δ) (hz : 0 < z) (hP : 0 < P)
    (hstop : q₁*index γ ≤ 1) :
    δ^(1-q₁*index γ) ≤ z^(1-q₁*index γ)*
      (CriticalWindow.speed δ z P)^(weight γ P q₁) := by
  rcases le_total δ z with h|h
  · rw [CriticalWindow.speed_eq hδ h,Real.one_rpow,mul_one]
    exact Real.rpow_le_rpow hδ.le h (sub_nonneg.mpr hstop)
  rw [CriticalWindow.speed,min_eq_right h,weight,CriticalTail.cutoff,
    Real.rpow_mul (by positivity) (3*P),Real.rpow_inv_rpow (by positivity) (by positivity),
    ← Real.mul_rpow hz.le (by positivity),mul_div_cancel₀ _ hz.ne']

theorem convert_scale (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hX : 0 < X) (hM : 0 < M)
    (hz : z = X*M^(P-Q)) (hB : B = LossWindow.frequency γ Q X M) :
    M^(p₁-1)*(X*M^(1-Q)) = B^q₁ * z^(1-q₁*index γ) := by
  have hz' : 0 < z := hz.symm ▸ (by positivity : 0 < X*M^(P-Q))
  have hs : B = z^(index γ)*M^(P*ν₀/3) := by
    have hh := scaled hP he hX hM hz 1
    rw [BalanceTail.rate,one_mul,one_mul] at hh
    exact hB.trans hh
  have he' : P*ν₀/3*q₁ = p₁-P := by
    linarith only [congrArg (P*·) hscale,congrArg (p₁*·) he]
  rw [hs,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hz'.le,
    ← Real.rpow_mul hM.le,he',← rescale hM hz 1]
  calc
    _ = (M^(p₁-1)*M^(1-P))*z := by ring
    _ = M^(p₁-P)*z := by rw [← Real.rpow_add hM]; ring_nf
    _ = M^(p₁-P)*(z^(index γ*q₁)*z^(1-q₁*index γ)) := by
      rw [← Real.rpow_add hz',show index γ*q₁+(1-q₁*index γ) = 1 by ring,Real.rpow_one]
    _ = _ := by ring

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
