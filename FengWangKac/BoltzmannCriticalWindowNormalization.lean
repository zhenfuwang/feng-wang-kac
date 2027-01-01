import FengWangKac.BoltzmannCriticalWindowContact

/-! # The critical time rate and the velocity threshold at a moving density scale -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalWindow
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

def factor (γ z : ℝ) := max 1 (z^(index γ))
def budget (K γ z e M : ℝ) := K*factor γ z*M^e
def speed (δ z W₀ : ℝ) := CriticalTail.cutoff δ (min δ z) W₀

theorem factor_one (γ z : ℝ) : 1 ≤ factor γ z := le_max_left _ _
theorem factor_pos (γ z : ℝ) : 0 < factor γ z := one_pos.trans_le (factor_one _ _)

theorem unit (h : Choice b ν₀ l R K W₀ Q L δ) : δ ≤ 1 := by
  by_contra! hd
  have he := Real.one_lt_rpow hd (show (0:ℝ) < 1/3 by norm_num)
  have hh := he.trans_le (le_mul_of_one_le_left (zero_lt_one.trans he).le h.large)
  linarith only [hh,h.narrow,Real.pi_le_four]

theorem small_factor (hγ : VerySoft γ) (hz : 0 < z) (hu : z ≤ 1) :
    factor γ z = 1 :=
  max_eq_left (Real.rpow_le_one hz.le hu (index_mem hγ).1.le)

theorem factor_bound (hγ : VerySoft γ) (hz : 0 < z) (hd : δ ≤ 1) :
    factor γ z * min δ z ≤ z := by
  rcases le_total z 1 with h|h
  · rw [small_factor hγ hz h,one_mul]
    exact min_le_right _ _
  have he : factor γ z ≤ z := by
    refine max_le h ?_
    exact (Real.rpow_le_rpow_of_exponent_le h (index_mem hγ).2.le).trans_eq (Real.rpow_one z)
  exact (mul_le_of_le_one_right (factor_pos γ z).le ((min_le_left _ _).trans hd)).trans he

theorem budget_pos (hK : 0 < K) (hM : 0 < M) (γ z e : ℝ) :
    0 < budget K γ z e M :=
  mul_pos (mul_pos hK (factor_pos _ _)) (Real.rpow_pos_of_pos hM _)

theorem speed_one (hδ : 0 < δ) (hz : 0 < z) (hW : 0 < W₀) :
    1 ≤ speed δ z W₀ := cutoff_one (lt_min hδ hz) (min_le_left _ _) hW

theorem speed_eq (hδ : 0 < δ) (he : δ ≤ z) (W₀ : ℝ) :
    speed δ z W₀ = 1 := by
  rw [speed,min_eq_left he,CriticalTail.cutoff,div_self hδ.ne',Real.one_rpow]

theorem cost (hγ : VerySoft γ) (hd : 0 < δ) (hu : δ ≤ 1) (hz : 0 < z) (hW : 0 < W₀) :
    factor γ z * (δ*(speed δ z W₀)^(-(3*W₀))) ≤ z := by
  rw [speed,cutoff_payment hd (lt_min hd hz) hW]
  exact factor_bound hγ hz hu

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
