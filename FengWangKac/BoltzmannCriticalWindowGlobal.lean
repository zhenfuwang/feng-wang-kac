import FengWangKac.BoltzmannCriticalWindowSparse

/-! # Uniform entropic chaos and the necessary concentration on critical time windows -/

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

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hc' : 0 < c)
    (hd' : -2-γ < d*(P*ν₀/3)) :
    ∃ δ > (0:ℝ), (∀ T > (0:ℝ), Sparse u T P (P*ν₀/3) c (3/ν₀) d δ) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C A L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  obtain ⟨δ,hδ,hh⟩ := sparse_criterion hl hb hc hP he hc' hd'
  refine ⟨δ,hδ,?_⟩
  rw [← LeftPeak.global_iff hl hf hb hg hd hc]
  constructor
  · intro h t ht
    exact LeftPeak.regular ((hh t ht).mp (h t ht)) _
  intro h t ht
  exact (hh t ht).mpr (not_not.mp ((LeftPeak.type_iff hl hb hc ht).not.mp (h t ht)))

theorem uniform_chaos (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hc' : 0 < c)
    (hd' : -2-γ < d*(P*ν₀/3)) :
    ∃ δ > (0:ℝ), (∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      Sparse u T P (P*ν₀/3) c (3/ν₀) d δ) →
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  obtain ⟨δ,hδ,hh⟩ := sparse_criterion hl hb hc hP he hc' hd'
  refine ⟨δ,hδ,fun h => ?_⟩
  exact LeftPeak.uniform_chaos hl hf hb hg hd hc (fun t ht he =>
    LeftPeak.regular ((hh t ht).mp (h t ht he)) _)

/-- Excess must be detectable in every sufficiently high range if the slice is singular. -/
theorem concentration (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hc' : 0 < c)
    (hd' : -2-γ < d*(P*ν₀/3)) :
    ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ U : ℝ in atTop,
      ∃ M ∈ Ico U (U^d), ∃ V ∈ Ico 1 (M^ε),
      δ*V^(-(3*(3/ν₀)))*M^(1-P-P*ν₀/3) <
        ∫ t in (T-c/M^(P*ν₀/3))..T, exterior u M V t := by
  obtain ⟨δ,hδ,hh⟩ := sparse_criterion hl hb hc hP he hc' hd'
  have hn := (hh T ht).not.mpr hs
  refine ⟨δ,hδ,fun ε hε => ?_⟩
  have hf := not_frequently.mp (fun h => hn ⟨ε,hε,h⟩)
  filter_upwards [hf] with U hu
  unfold test at hu
  push_neg at hu
  exact hu

theorem failure (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded S.soft) u) :
    ∃ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) ∧
      ∀ P c d : ℝ, 0 < P → P*(3+γ+ν₀) = 3 → 0 < c → -2-γ < d*(P*ν₀/3) →
      ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ U : ℝ in atTop,
        ∃ M ∈ Ico U (U^d), ∃ V ∈ Ico 1 (M^ε),
        δ*V^(-(3*(3/ν₀)))*M^(1-P-P*ν₀/3) <
          ∫ t in (T-c/M^(P*ν₀/3))..T, exterior u M V t := by
  obtain ⟨T,hT,hs,_,hp,_⟩ := LeftPeak.loss_of_chaos hl hf hb hg hd hc hn
  exact ⟨T,hT,hp,fun _ _ _ hP he hc' hd' => concentration hl hb hc hT
    ((LeftPeak.type_iff hl hb hc hT).mp hs) hP he hc' hd'⟩

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
