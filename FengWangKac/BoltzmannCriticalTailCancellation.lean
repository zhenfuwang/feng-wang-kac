import FengWangKac.BoltzmannCriticalTailThreshold

/-! # Cancellation of the critical powers in the angular escape balance -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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

open HighTail (index index_mem)

theorem identity (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) :
    -(1/P)+index γ = -ν₀/3 := by
  have ha : 1/P = (3+γ+ν₀)/3 := (div_eq_div_iff hP.ne' (by norm_num)).mpr (by
    linarith only [he])
  rw [ha,index]
  ring

theorem scaled (_hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hX : 0 < X) (hM : 0 < M) (hz : z = X*M^(P-Q)) (K : ℝ) :
    BalanceTail.rate γ Q K X M = K*z^(index γ)*M^(P*ν₀/3) := by
  have hh : BalanceTail.exponent γ Q = (P-Q)*index γ + P*ν₀/3 := by
    unfold BalanceTail.exponent index
    linarith only [he]
  rw [hz,Real.mul_rpow hX.le (by positivity),← Real.rpow_mul hM.le,
    BalanceTail.rate,hh,Real.rpow_add hM]
  ring

theorem Choice.wins (h : Choice b ν₀ l R K P Q L δ)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hX : 0 < X) (hM : 0 < M) (hz : z = X*M^(P-Q)) :
    2*retention R (cutoff δ z P)*(4*b.betaTwo*BalanceTail.rate γ Q K X M*(2^Q+1)) <
      bandCost l 1 ν₀*((radius L z M P)⁻¹)^ν₀/2 := by
  have hz' : 0 < z := hz.symm ▸ (by positivity : 0 < X*M^(P-Q))
  have hL := one_pos.trans_le h.large
  have ha := mul_lt_mul_of_pos_right h.cost
    (by positivity : 0 < z^(-ν₀/3)*M^(P*ν₀/3))
  have hb : z^(-ν₀/3) = z^(-(1/P))*z^(index γ) := by
    rw [← Real.rpow_add hz',identity hP he]
  rw [retention,cutoff_cube h.positive hz' hP,scaled hP he hX hM hz,
    radius_cost hL hz' hM,hb]
  rw [hb,active] at ha
  linarith only [ha]

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
