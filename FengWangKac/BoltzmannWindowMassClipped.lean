import FengWangKac.BoltzmannWindowMassPressure
import FengWangKac.BoltzmannCappedLossDyadic

/-! # Critical scaling of the collision potential clipped at height M -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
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

open LocalMass LocalMass.Interior LocalMass.Kato

theorem clipped (hf : Density f) (hγ : VerySoft γ) (hr : 0 < r) (hM : 0 < M)
    (he : M*r^3 = η*r^κ) (hk' : γ + κ = -ν₀)
    (h : ∀ x, pressure f r (-γ) x ≤ K) :
    CappedLoss.Bound f γ M (η*Morrey.price γ*r^(-ν₀)+K) := by
  intro x
  have hp := hM
  have hm := hf.measurable
  have hk : 0 < -γ := by linarith only [hγ.2]
  have hh := (Morrey.scaled_price hγ hr).scale
    (show 0 ≤ M*r^γ by positivity)
  have he : M*r^γ * (r^3*Morrey.price γ) = η*Morrey.price γ*r^(-ν₀) := by
    have h₁ : r^γ*r^κ = r^(-ν₀) := by rw [← Real.rpow_add hr,hk']
    rw [← h₁]
    linear_combination r^γ*Morrey.price γ*he
  rw [he] at hh
  have hx := expectedReflection hh x
  have hz : Expected volume (Interior.cut f x (-γ) r) K := ⟨cut_int hf hk hr x,h x⟩
  refine (hx.add hz).mono (by fun_prop)
    (fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_min (hf.nonneg _) hp.le)) ?_
  intro v
  by_cases hv : ‖x-v‖ < r
  · rw [norm_sub_rev v]
    exact le_add_of_le_of_nonneg (Morrey.local_loss hr (min_le_right _ _) hv γ)
      (cut_nn hf _ _ _ _)
  have hu := le_of_not_gt hv
  rw [norm_sub_rev] at hu
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (localPower_nonneg _ _)) ?_
  rw [Interior.cut,neg_neg,max_eq_right hu,mul_comm (f v)]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem loss_bound (hf : Density f) (hγ : VerySoft γ) (hk : γ+κ = -ν₀)
    (hj : 1 ≤ j) (hC : 0 < C) (hp : C*(2:ℝ)^(-ν₀) + δ*2^κ ≤ C)
    (hr : 0 < r) (hd : 0 < d) (hh : ∀ a ∈ Icc d r, Small f κ j δ a)
    (hM : 0 < M) (he : M*d^3 = η*d^κ)
    (hn : η*Morrey.price γ ≤ C) (ha : (r/2)^γ ≤ C*d^(-ν₀)) :
    CappedLoss.Bound f γ M (3*C*d^(-ν₀)) := by
  intro v
  exact ((clipped hf hγ hd hM he hk
    (truncated hf hγ hk hj hC hp hr hd hh)) v).trans (by
      linarith only [ha,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ d^(-ν₀))])

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
