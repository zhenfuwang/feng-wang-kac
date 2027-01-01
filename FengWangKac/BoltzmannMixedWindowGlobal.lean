import FengWangKac.BoltzmannMixedWindowWeak

/-! # Mixed weak endpoint criteria for the full regularity and entropic chaos statements -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MixedWindow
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
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hq : 0 ≤ q₁) (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1) :
    ∃ K > (0:ℝ), ∃ δ > (0:ℝ), (∀ T > (0:ℝ), WeakDuration u T p₁ q₁ (weight γ P q₁) (-γ-2) K δ) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C A L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  obtain ⟨K,hK,δ,hδ,hh⟩ := weak_criterion hl hb hc hP he hq hp hscale hstop
  refine ⟨K,hK,δ,hδ,?_⟩
  rw [← LeftPeak.global_iff hl hf hb hg hd hc]
  constructor
  · intro h t ht
    exact LeftPeak.regular ((hh t ht).mp (h t ht)) _
  intro h t ht
  exact (hh t ht).mpr (not_not.mp ((LeftPeak.type_iff hl hb hc ht).not.mp (h t ht)))

theorem uniform_chaos (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hq : 0 ≤ q₁) (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1) :
    ∃ K > (0:ℝ), ∃ δ > (0:ℝ), (∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      WeakDuration u T p₁ q₁ (weight γ P q₁) (-γ-2) K δ) →
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  obtain ⟨K,hK,δ,hδ,hh⟩ := weak_criterion hl hb hc hP he hq hp hscale hstop
  refine ⟨K,hK,δ,hδ,fun h => ?_⟩
  exact LeftPeak.uniform_chaos hl hf hb hg hd hc (fun t ht he =>
    LeftPeak.regular ((hh t ht).mp (h t ht he)) _)

theorem failure (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded S.soft) u) :
    ∃ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) ∧
      ∀ P p₁ q₁ : ℝ, 0 < P → P*(3+γ+ν₀) = 3 → 0 ≤ q₁ → 2 ≤ p₁ →
      q₁*ν₀ = p₁*(3+γ+ν₀)-3 → q₁*index γ ≤ 1 →
      ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ U ∈ Ico (0:ℝ) T, ∀ C > (0:ℝ), ∃ᶠ B : ℝ in atTop,
      c < B*volume.real (large u U T p₁ q₁ (weight γ P q₁) (-γ-2) C K B) := by
  obtain ⟨T,hT,hs,_,ht,_⟩ := LeftPeak.loss_of_chaos hl hf hb hg hd hc hn
  have hn' := (LeftPeak.type_iff hl hb hc hT).mp hs
  refine ⟨T,hT,ht,fun P p₁ q₁ hP he hq hp hscale hstop => ?_⟩
  obtain ⟨K,hK,c,hc',hh⟩ := weak_criterion hl hb hc hP he hq hp hscale hstop
  refine ⟨K,hK,c,hc',fun U hu C hC => ?_⟩
  by_contra h
  rw [not_frequently] at h
  exact hn' ((hh T hT).mp ⟨U,hu,C,hC,h.mono fun _ h => le_of_not_gt h⟩)

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
