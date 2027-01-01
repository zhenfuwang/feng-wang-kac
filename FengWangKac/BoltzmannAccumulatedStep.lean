import FengWangKac.BoltzmannAccumulatedFrame

/-! # A single integrating factor pays for all the preceding density levels -/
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

namespace FrameData

variable (D₃ : FrameData b u γ ν₀ l κ j Q R C η δ T H h U X)
include D₃

theorem step (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hF : Covers u γ j ν₀ T (H*ratio h ν₀) a F₁)
    (hM : 0 < M) (ha : a ≤ rad η h M)
    (h₀ : Level u (budget X (toll b Q C δ) F₁) T H h ν₀ η Q (M/2)) :
    Level u (budget X (toll b Q C δ) F₁) T H h ν₀ η Q M := by
  rcases le_total M U with hm|hm
  · exact D₃.initial hl hF hM hm
  intro t ht hτ
  have hx := one_pos.trans_le D₃.level
  have hη := D₃.params.level
  have hg := (WindowMass.gap hM D₃.order D₃.exponent hη D₃.delay T).trans_le hτ
  let s := edge T H h ν₀ η (M/2)
  have hs : 0 ≤ s := D₃.start _ hm
  have hs' : s ∈ Ico (0:ℝ) T := ⟨hs,hg.trans ht.2⟩
  have hc := D₃.params.positive
  have hp := b.second_pos
  have hd := rad_pos hη hM h
  let K := toll b Q C δ
  let Z := budget X K F₁
  let J := b.betaTwo*(3*C*(rad η h M)^(-ν₀))*M^(1-Q)
  have hK : 0 < K := toll_pos b Q hc D₃.params.small
  have hi : tail M (u s) ≤ Z s * (J*(t-s)) := by
    refine (tail_mono (hl.density s hs) (half_pos hM) (half_le_self hM.le)).trans
      ((h₀ s hs' le_rfl).trans ?_)
    have hh := WindowMass.lag hM D₃.order D₃.exponent hη hc (budget_pos hx K F₁ s) D₃.lag_eq hτ
    exact hh.trans_eq (by unfold J Z s; ring)
  by_contra! he
  obtain ⟨y,hy,he',hv⟩ := Accumulated.contact hl hs hg.le hM
    (by positivity : 0 < M^(1-Q)) (by unfold J; positivity : 0 < J)
    (budget_pos hx K F₁) (fun t => mul_nonneg hK.le (hF.nonneg t))
    (budget_deriv X K hF.cont) hi he
  have hy' : y ∈ Ico (0:ℝ) T := ⟨hs.trans hy.1.le,hy.2.trans_lt ht.2⟩
  have hr := D₃.range _ hm
  have hz := hF.bound _ ⟨ha,hr⟩ y ⟨by
    rw [mul_assoc,← WindowMass.twice hη hM]
    exact hy.1,hy'.2⟩ hy'.1
  refine no_contact D₃.params hl hb hy'.1 (D₃.reserve _ hy'.1) ⟨hd,hr⟩ hM
    (rad_level hη hM D₃.order D₃.index) (hF.nonneg _) hz
    (budget_pos hx K F₁ y) (h₀ y hy' hy.1.le) he' ?_
  refine le_trans (le_of_eq ?_) hv
  unfold J K
  ring

end FrameData

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
