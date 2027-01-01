import FengWangKac.BoltzmannThermalCoolingGlobal
import FengWangKac.BoltzmannStabilityDistance

/-! # Uniform collision estimates on a kinetic interval -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Neighborhood
open ThermalTail
open HighTail (index index_mem)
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
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
variable {γ₁ γ₂ γ₃ C₄ a₅ B₄ L₄ A₄ H₃ H₄ e₃ D₂ d₃ τ₃ K₃ : ℝ}
variable {q₀ q₁ q₂ : ℝ → Velocity → ℝ}
open LongTime

theorem power_mono (he : γ₀ ≤ γ) (hP : 0 < P) :
    exponent γ P ≤ exponent γ₀ P := by
  unfold exponent index
  linarith only [mul_le_mul_of_nonneg_left he hP.le]

theorem prices_common (h₀ : VerySoft γ₀) (hP : 3 < P)
    (hh : 0 < exponent γ₂ P) :
    ∃ K > (0:ℝ), ∀ γ ∈ Icc γ₀ γ₂, VerySoft γ →
      Prices γ P (Morrey.price γ + 2) K := by
  let B := Morrey.price γ₀
  have hd := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hh)
  let K := max (max (B+(B+2)) 1) (2*(B+1)/(2^(exponent γ₂ P)-1))
  have hk : 0 < K := one_pos.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hs : 2*(B+1) ≤ K*(2^(exponent γ₂ P)-1) := (div_le_iff₀ hd).mp (le_max_right _ _)
  have hb : B+(B+2) ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨K,hk,fun γ he hγ => ?_⟩
  have hi : Morrey.price γ ≤ B :=
    integral_mono hγ.localPower_integrable h₀.localPower_integrable
      (Stability.local_le hγ he.1)
  refine ⟨hk,by linarith only [hi,hb],?_⟩
  have hr := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one_le_two (power_mono he.2 (by linarith only [hP] : 0 < P))) hk.le
  linarith only [hi,hs,hr]

theorem rate_uniform (h₀ : VerySoft γ₀) (hγ : VerySoft γ) (he : γ₀ ≤ γ)
    (hP : 0 < P) (hK : 0 < K) (hX : 1 ≤ X) (hM : 1 ≤ M) :
    rate γ P K X M ≤ rate γ₀ P (K*X) X M := by
  have hx := one_pos.trans_le hX
  have hm := one_pos.trans_le hM
  have h₁ := (Real.rpow_le_rpow_of_exponent_le hX (index_mem hγ).2.le).trans_eq
    (Real.rpow_one _)
  have h₂ : 1 ≤ X^(index γ₀) := Real.one_le_rpow hX
    (index_mem h₀).1.le
  exact mul_le_mul ((mul_le_mul_of_nonneg_left h₁ hK.le).trans
    (le_mul_of_one_le_right (by positivity) h₂))
    (Real.rpow_le_rpow_of_exponent_le hM (power_mono he hP)) (by positivity) (by positivity)

end BalanceTail.Neighborhood
end FengWangKac.Boltzmann.Continuation.Viscosity
