import FengWangKac.BoltzmannAccumulatedStep

/-! # Uniform tail bounds with a single logarithmic allowance for the entire range -/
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

theorem rad_mono (hη : 0 < η) (hh : 0 < h) (hM : 0 < M) (hMN : M ≤ N₀) :
    rad η h N₀ ≤ rad η h M :=
  Real.rpow_le_rpow (div_nonneg hη.le (hM.le.trans hMN))
    (div_le_div_of_nonneg_left hη.le hM hMN) (by positivity)

namespace FrameData

variable (D₃ : FrameData b u γ ν₀ l κ j Q R C η δ T H h U X)
include D₃

theorem iterate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hF : Covers u γ j ν₀ T (H*ratio h ν₀) a F₁)
    (hM : 0 < M) (ha : a ≤ rad η h M) :
    Level u (budget X (toll b Q C δ) F₁) T H h ν₀ η Q M := by
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  induction i generalizing M with
  | zero =>
    rw [pow_zero] at hi
    exact D₃.initial hl hF hM (hi.le.trans D₃.base)
  | succ i ih =>
    rw [pow_succ] at hi
    exact D₃.step hl hb hF hM ha (ih (half_pos hM)
      (ha.trans (rad_mono D₃.params.level D₃.order (half_pos hM) (half_le_self hM.le)))
      ((div_lt_iff₀ zero_lt_two).mpr hi))

theorem uniform_level (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hF : Covers u γ j ν₀ T (H*ratio h ν₀) a F₁)
    (hM : 0 < M) (ha : a ≤ rad η h M)
    (hu : 0 < U₀) (h₄ : toll b Q C δ*(∫ y in (0:ℝ)..T, F₁ y) ≤ log U₀)
    (ht : t ∈ Ico 0 T) (he : edge T H h ν₀ η M ≤ t) :
    tail M (u t) ≤ X*U₀*M^(1-Q) := by
  have hx := one_pos.trans_le D₃.level
  have h₀ := toll_pos b Q D₃.params.positive D₃.params.small
  exact (D₃.iterate hl hb hF hM ha t ht he).trans
    (mul_le_mul_of_nonneg_right
      (budget_upper hx h₀ hF.cont hF.nonneg hu h₄ ⟨ht.1,ht.2.le⟩) (by positivity))

end FrameData

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
