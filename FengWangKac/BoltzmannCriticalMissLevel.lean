import FengWangKac.BoltzmannCriticalMissGrid

/-! # Comparing a single lag-dependent level to the failing level -/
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
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

def level (H θ e X r : ℝ) := (H/(X^θ*r))^e⁻¹ / 2

theorem level_bounds (hX : 0 < X) (hH : 0 < H) (he : 0 < e)
    (hM : 0 < M) (hd : 0 < d) (hD : H+B*H ≤ H*d^e)
    (hr : H/(X^θ*M^e) ≤ r) (hr' : r ≤ B*H/(X^θ*M^e)) :
    0 < level H θ e X r ∧ level H θ e X r ≤ M/2 ∧ M ≤ (2*d)*level H θ e X r := by
  have hR : 0 < X^θ*M^e := by positivity
  have hr₀ := (div_pos hH hR).trans_le hr
  have hx : 0 < H/(X^θ*r) := by positivity
  have h₀ := (div_le_iff₀ hR).mp hr
  have h₁ := (le_div_iff₀ hR).mp hr'
  let y := (H/(X^θ*r))^e⁻¹
  have hy : 0 < y := by unfold y; positivity
  have hy' : y^e = H/(X^θ*r) := Real.rpow_inv_rpow hx.le he.ne'
  have h₂ : y ≤ M := by
    apply (Real.rpow_le_rpow_iff hy.le hM.le he).mp
    rw [hy',div_le_iff₀ (by positivity)]
    exact h₀.trans_eq (by ring)
  have h₃ : M ≤ d*y := by
    apply (Real.rpow_le_rpow_iff hM.le (mul_pos hd hy).le he).mp
    rw [Real.mul_rpow hd.le hy.le,hy',← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hH,hD,h₁]
  exact ⟨half_pos hy,div_le_div_of_nonneg_right h₂ zero_le_two,h₃.trans_eq (by unfold y level; ring)⟩

theorem one_level (hf : Density f) (hX : 0 < X) (hd : 0 < d)
    (hM : 0 < M) (hp : 3 ≤ P)
    (hL : 0 < L ∧ L ≤ M/2 ∧ M ≤ (2*d)*L)
    (h : X*M^(1-P)/2 < tail (M/2) f) :
    (2*d)^(1-P)/2 * X * L^(1-P) < tail L f := by
  have hx := Real.rpow_le_rpow_of_nonpos hM hL.2.2 (by linarith : 1-P ≤ 0)
  rw [Real.mul_rpow (by positivity) hL.1.le] at hx
  refine lt_of_le_of_lt ?_ (h.trans_le (tail_mono hf hL.1 hL.2.1))
  linarith only [mul_le_mul_of_nonneg_left hx hX.le]

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
