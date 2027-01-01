import FengWangKac.BoltzmannAccumulatedFlux

/-! # At first contact the accumulated cost rules out a large instantaneous potential -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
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
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}

def price (b : Angular) (Q : ℝ) := 16*b.betaTwo*(2^Q+1)

def toll (b : Angular) (Q C δ : ℝ) :=
  price b Q + (price b Q + 3*b.betaTwo)*C / min δ C + 1

theorem price_pos (b : Angular) (Q : ℝ) : 0 < price b Q := by
  have := b.second_pos
  unfold price
  positivity

theorem toll_pos (b : Angular) (Q : ℝ) (hc : 0 < C) (hδ : 0 < δ) :
    0 < toll b Q C δ := by
  have := price_pos b Q
  have := b.second_pos
  unfold toll
  positivity

theorem small_at_contact (hc : 0 < C) (hδ : 0 < δ) (hK : 0 < K) (hY : 0 < Y)
    (h : -(b.betaTwo*(3*C*K)*Y)+toll b Q C δ*Z*Y ≤ price b Q*(C*K+Z)*Y) :
    Z < min δ C*K := by
  have ha := b.second_pos
  have hp := price_pos b Q
  have hn := lt_min hδ hc
  have hz : -(b.betaTwo*(3*C*K))+toll b Q C δ*Z ≤ price b Q*(C*K+Z) :=
    le_of_mul_le_mul_right (by linarith only [h]) hY
  by_contra! he
  have hf : 0 < Z := (mul_pos hn hK).trans_le he
  have hm : 0 < (price b Q + 3*b.betaTwo)*C / min δ C := by positivity
  have hi := mul_le_mul_of_nonneg_left he hm.le
  rw [← mul_assoc,div_mul_cancel₀ _ hn.ne'] at hi
  unfold toll at hz
  linarith only [hz,hf,hi]

structure Controls (f : Velocity → ℝ) (γ j d Z : ℝ) : Prop where
  potential : ∀ x, pressure f d (-γ) x ≤ Z
  weighted : ∀ x, d^γ * ((bracket x ^ j)^3 * (∫ y in closedBall x d, f y)) ≤ Z

theorem Controls.small (h : Controls f γ j d Z) (hk : γ + κ = -ν₀)
    (hd : 0 < d) (hz : Z ≤ δ*d^(-ν₀)) : Small f κ j δ d := by
  intro v
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hd γ)
  refine (h.weighted v).trans (hz.trans_eq ?_)
  rw [mul_left_comm,← Real.rpow_add hd,hk]

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
