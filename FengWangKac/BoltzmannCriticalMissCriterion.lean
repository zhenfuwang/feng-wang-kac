import FengWangKac.BoltzmannAdaptiveMeanCriterion
import FengWangKac.BoltzmannCriticalMissDuration

/-! # A finite unweighted weak bound on the critical mixed line -/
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

/-- A failure of the mean bound forces arbitrarily large duration constants
for each fixed threshold and every density cut. -/
theorem divergence (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hp₁ : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ < 1)
    (hu : U < T) (hC : 0 < C) (F₀ Z : ℝ) :
    ∃ᶠ B : ℝ in atTop, Z < B*volume.real
      (MixedWindow.large u U T p₁ q₁ 0 (-γ-2) C F₀ B) := by
  have hv := hb.exponent.1
  let P := 3/(3+γ+ν₀)
  have he : P*(3+γ+ν₀) = 3 := div_mul_cancel₀ _ (by linarith [S.soft.1])
  have hp : 3 < P := LocalMass.Kato.InteriorTrace.CriticalBand.exponent_gt S.soft hv hc
  have hp' : 0 < P := by linarith
  have ha : 0 < BalanceTail.exponent γ P := by rw [CriticalWindow.exponent_eq he]; positivity
  obtain ⟨K,hk⟩ := BalanceTail.prices γ P (Fisher.information f) ha
  exact diverge hl hb hc ht ((mean_criterion hl hb hc ht).not.mpr hs) hp.le he ha hk
    hp₁ hscale hstop hu hC F₀ Z

def Finite (u : ℝ → Velocity → ℝ) (T γ p q : ℝ) :=
  ∃ K > (0:ℝ), ∃ c > (0:ℝ), MixedWindow.WeakDuration u T p q 0 (-γ-2) K c

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hp : 2 ≤ p₁) (hq : 0 ≤ q₁)
    (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ < 1) :
    Finite u T γ p₁ q₁ ↔ LocallyBounded u T := by
  constructor
  · rintro ⟨K,_,c,_,U,hu,C,hC,hh⟩
    by_contra hs
    exact ((divergence hl hb hc ht hs hp hscale hstop hu.2 hC K c).and_eventually hh).exists.elim
      fun _ h => h.1.not_ge h.2
  intro h
  exact ⟨1,one_pos,1,one_pos,MixedWindow.regular hl ht h (by linarith [hb.exponent.1])
    (by linarith) hq _ one_pos one_pos⟩

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
