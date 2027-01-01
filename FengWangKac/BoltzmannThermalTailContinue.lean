import FengWangKac.BoltzmannThermalTailChoice
import FengWangKac.BoltzmannCapMassSingular
import FengWangKac.BoltzmannTerminalAlternative

/-! # Extending the weak distribution estimate through a possible first singular time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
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

theorem Guard.through (h : Guard b γ ν₀ l R B K P X V₀ N₀ n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hf : Datum f C a L)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀))
    (hi : Decay f P (X/2^P)) (hN : moment (2*(n+6)) f ≤ N₀)
    (hT : 0 < T)
    (hz : ∀ ⦃r c C' a' A L' : ℝ⦄ ⦃q : ℝ → Velocity → ℝ⦄, r ≤ T →
      LogSolution b γ q r c C' a' A L' → q 0 = f → Low u b γ r K P X V₀) :
    Solvable b γ f T ∧ ∀ t ∈ Icc 0 T, Decay (u t) P X := by
  have h₁ (t : ℝ) (ht : t ≤ T) (he : Solvable b γ f t) :
      ∀ r ∈ Icc 0 t, Decay (u r) P X := by
    obtain ⟨q,_,_,_,_,_,h₀,hq⟩ := he
    exact h.interval hl hb hq h₀ hi hN (hz ht hq h₀)
  suffices hs : Solvable b γ f T from ⟨hs,h₁ T le_rfl hs⟩
  rcases Terminal.lifespan hf hb S.soft with h₀|⟨τ,hτ⟩
  · exact h₀ T hT
  refine (hτ.2 T hT).mpr (lt_of_not_ge fun ht => ?_)
  have hh : Decay (u τ) P X := by
    apply close hl le_rfl hτ.1
    intro t he
    rcases he.1.eq_or_lt with h0|h0
    · rw [← h0,hl.initial]
      exact h.start hi
    exact h₁ t (he.2.le.trans ht) ((hτ.2 t h0).mpr he.2) _ (right_mem_Icc.mpr h0.le)
  have hP : 0 < P := by linarith only [h.power]
  have ha := (div_lt_iff₀' hP).mpr hp
  exact CapMass.no_power hl hf hb hg hd rfl (by linarith only [hc]) hτ
    (by linarith only [ha] : -(γ+ν₀) < 3-3/P) _ (hh.growth (hl.density _ hτ.1.le) hP)

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
