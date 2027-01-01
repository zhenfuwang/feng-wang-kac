import FengWangKac.BoltzmannWindowMassClock

/-! # A dyadic waiting time at the exact angular exponent -/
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

def delay (b : Angular) (h ν₀ Q C : ℝ) :=
  2^Q/(b.betaTwo*(3*C)*(ratio h ν₀ - 1))

theorem delay_pos (b : Angular) (hh : 0 < h) (hn : 0 < ν₀) (hC : 0 < C) (Q : ℝ) :
    0 < delay b h ν₀ Q C := by
  have := b.second_pos
  have := sub_pos.mpr (ratio_gt hh hn)
  unfold delay
  positivity

def edge (T H h ν₀ η M : ℝ) := T - H*(rad η h M)^ν₀

theorem gap (hM : 0 < M) (hh : 0 < h) (hn : 0 < ν₀) (hη : 0 < η)
    (hH : 0 < H) (T : ℝ) :
    edge T H h ν₀ η (M/2) < edge T H h ν₀ η M := by
  rw [edge,edge,twice hη hM]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left
    (Real.rpow_pos_of_pos (rad_pos hη hM _) _) (ratio_gt hh hn)) hH) _

theorem lag (hM : 0 < M) (hh : 0 < h) (hn : 0 < ν₀) (hη : 0 < η)
    (hC : 0 < C) (hX : 0 < X) (he : H = delay b h ν₀ Q C)
    (ht : edge T H h ν₀ η M ≤ t) :
    X*(M/2)^(1-Q) ≤
      b.betaTwo * (3*C*(rad η h M)^(-ν₀)) * (X*M^(1-Q)) *
        (t-edge T H h ν₀ η (M/2)) := by
  have hp := b.second_pos
  have hd := rad_pos hη hM h
  have he' := sub_pos.mpr (ratio_gt hh hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) (by positivity))
  rw [CriticalTail.previous hM,edge,edge,twice hη hM,he,delay,Real.rpow_neg hd.le]
  refine (mul_le_mul_of_nonneg_right (half_le_self (by positivity : 0 ≤ (2:ℝ)^Q))
    (by positivity : 0 ≤ X*M^(1-Q))).trans_eq ?_
  field_simp
  ring

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
