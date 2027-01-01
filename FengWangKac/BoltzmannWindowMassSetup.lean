import FengWangKac.BoltzmannWindowMassSteep
import FengWangKac.BoltzmannWindowMassDelay

/-! # Comparing nested windows for the critical ball test -/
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

/-- Critical mass in backward windows of exactly the angular duration. -/
def Test (u : ℝ → Velocity → ℝ) (T κ ν₀ j δ H : ℝ) : Prop :=
  ∃ r > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) r, ∀ t ∈ Ioo (T-H*a^ν₀) T, Small (u t) κ j δ a

structure Setup (b : Angular) (u : ℝ → Velocity → ℝ)
    (γ ν₀ l κ j Q R C η δ T H h U X r : ℝ) : Prop where
  params : Params b γ ν₀ l κ j Q R C η δ
  order : 0 < h
  index : h+κ = 3
  power : 1 < Q
  exponent : 0 < ν₀
  lag_eq : H = delay b h ν₀ Q C
  base : 1 ≤ U
  budget : U^(Q-1) ≤ X
  radius : 0 < r
  reserve : ∀ t ≥ (0:ℝ), Ready (u t) γ R
  test : ∀ a ∈ Ioc (0:ℝ) r, ∀ t ∈ Ioo (T-H*ratio h ν₀*a^ν₀) T, Small (u t) κ j δ a
  start : ∀ M ≥ U, 0 ≤ edge T H h ν₀ η (M/2)
  range : ∀ M ≥ U, rad η h M ≤ min r 1
  outer : ∀ M ≥ U, (r/2)^γ ≤ C*(rad η h M)^(-ν₀)

def Stage (u : ℝ → Velocity → ℝ) (T H h ν₀ η X Q M : ℝ) : Prop :=
  ∀ t ∈ Ico (0:ℝ) T, edge T H h ν₀ η M ≤ t → tail M (u t) ≤ X*M^(1-Q)

namespace Setup
variable (D₂ : Setup b u γ ν₀ l κ j Q R C η δ T H h U X r)
include D₂

theorem level : 1 ≤ X :=
  (Real.one_le_rpow D₂.base (by linarith only [D₂.power] : 0 ≤ Q-1)).trans D₂.budget

theorem delay : 0 < H := D₂.lag_eq.symm ▸ delay_pos b D₂.order D₂.exponent D₂.params.positive Q

theorem initial (hl : S.Limit φ u) (ht : 0 ≤ t) (hM : 0 < M) (hm : M ≤ U) :
    tail M (u t) ≤ X*M^(1-Q) := by
  have he := (Real.rpow_le_rpow hM.le hm (by linarith only [D₂.power] : 0 ≤ Q-1)).trans D₂.budget
  refine (tail_le_one (hl.density _ ht) hM).trans ?_
  rw [show 1-Q = -(Q-1) by ring,Real.rpow_neg hM.le,← div_eq_mul_inv,
    one_le_div (by positivity)]
  exact he

theorem control (hm : U ≤ M) (ht : t ∈ Ioo (edge T H h ν₀ η (M/2)) T) :
    ∀ a ∈ Icc (rad η h M) r, Small (u t) κ j δ a := by
  have hM := one_pos.trans_le (D₂.base.trans hm)
  have hη := D₂.params.level
  have hd := rad_pos hη hM h
  have hp := D₂.delay
  have hq := one_pos.trans (ratio_gt D₂.order D₂.exponent)
  intro a ha
  refine D₂.test a ⟨hd.trans_le ha.1,ha.2⟩ t ⟨lt_of_le_of_lt ?_ ht.1,ht.2⟩
  rw [edge,twice hη hM,mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le ha.1 D₂.exponent.le) hq.le) hp.le) _

end Setup

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
