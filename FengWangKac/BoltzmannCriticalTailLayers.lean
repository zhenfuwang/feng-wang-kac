import FengWangKac.BoltzmannCriticalTailCubic

/-! # From a bounded range of distribution estimates to small exterior excess -/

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

theorem finite_range (hf : Density f) (hM : 0 < M) (hU : 1 ≤ U)
    (hP : 2 ≤ P) (hδ : 0 < δ)
    (hn : 3*P ≤ (n:ℝ)) (hc : Expected volume (fun v => bracket v^n*f v^3) B)
    (hB : 0 ≤ B) (he : B*M^(-2*d) ≤ δ/4*M^(1-P))
    (hh : ∀ L ∈ Ico M (M^d), volume.real (region L U f) ≤ δ/8*U^(-(3*P))*L^(-P)) :
    remainder M U f ≤ δ*U^(-(3*P))*M^(1-P)/2 := by
  have hu := one_pos.trans_le hU
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (M^d/M) (by norm_num : (1:ℝ) < 2)
  have hw : M^d ≤ M*2^i := by rw [mul_comm]; exact ((div_lt_iff₀ hM).mp hi).le
  let X := δ/8*U^(-(3*P))
  let Y := B*U^(-(3*P))*M^(-2*d)
  have h₁ : ∀ L ∈ Ico M (M^d), L^P * volume.real (region L U f) ≤ X := by
    intro L hL
    have hl := hM.trans_le hL.1
    have hm := hh L hL
    rw [Real.rpow_neg hl.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hm
    exact (mul_comm _ _).le.trans hm
  have h₂ : ∀ L ≥ M^d, remainder L U f ≤ Y := by
    intro L hL
    have hp := (Real.rpow_pos_of_pos hM d).trans_le hL
    apply (remote hf hp hU hn hc).trans
    unfold Y
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show -2*d = d*(-2) by ring,Real.rpow_mul hM.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hL (by norm_num)
  refine (sum_layers hf hM hP (by unfold X; positivity : 0 ≤ X) h₁ h₂ i hw).trans ?_
  unfold X Y
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ U^(-(3*P)))]

/-- A critical distribution test with a shrinking left window for each density level. -/
def Light (u : ℝ → Velocity → ℝ) (T P a δ : ℝ) : Prop :=
  ∀ᶠ M : ℝ in atTop, ∀ t ∈ Ioo (T-M^(-a)) T, ∀ U ≥ (1:ℝ),
    volume.real (region M U (u t)) ≤ δ*U^(-(3*P))*M^(-P)

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
