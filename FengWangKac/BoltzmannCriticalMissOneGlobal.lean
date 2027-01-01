import FengWangKac.BoltzmannCriticalMissOneTest

/-! # Global continuation and uniform chaos with one cutoff on a grid -/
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

theorem sampled_global (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hp : 3 ≤ P) (he : P*(3+γ+ν₀) = 3) (hB : 1 ≤ B) :
    ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ G, Covers G B →
    ((∀ T > (0:ℝ), Sampled u T P (index γ) (P*ν₀/3) H c G) ↔
      ∃ g, GlobalClassical b γ g ∧ Conclusions b γ f C A L g (particles hf.slice hb.folded S.soft) ∧
        ∀ t ≥ 0, u t =ᵐ[volume] g t) ∧
    ((∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      Sampled u T P (index γ) (P*ν₀/3) H c G) →
      UniformChaos (particles hf.slice hb.folded S.soft) u) := by
  obtain ⟨H,hH,c,hc',hh⟩ := sampled_iff hl hb hc hp he hB
  obtain ⟨δ,hδ,h⟩ := WindowMass.criterion hl hb hc one_pos
  refine ⟨H,hH,c,hc',fun G hG => ⟨?_,?_⟩⟩
  · rw [← h.global_iff hl hf hb hg hd hc]
    exact ⟨fun hw t ht => (h t ht).mpr ((hh G hG t ht).mp (hw t ht)),
      fun hw t ht => (hh G hG t ht).mpr ((h t ht).mp (hw t ht))⟩
  exact fun hw => h.uniform_chaos hl hf hb hg hd hc fun T ht hs =>
    (h T ht).mpr ((hh G hG T ht).mp (hw T ht hs))

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
