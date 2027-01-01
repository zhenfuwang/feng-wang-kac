import FengWangKac.BoltzmannLocalFisherCriterion

/-! # Global classical solutions and time-uniform chaos via local Fisher or translations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

theorem budget_global_iff (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ T > (0:ℝ), LocalBudget S φ T (-γ-ν₀)) ↔
    ∃ g, GlobalClassical b γ g ∧ Conclusions b γ f C A L g (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] g t := by
  obtain ⟨δ,hδ,h⟩ := WindowMass.criterion hl hb hc one_pos
  rw [← h.global_iff hl hf hb hg hd hc]
  exact ⟨fun hw t ht => (h t ht).mpr ((budget_iff hl hb hc ht).mp (hw t ht)),
    fun hw t ht => (budget_iff hl hb hc ht).mpr ((h t ht).mp (hw t ht))⟩

/-- It suffices to test the local Fisher bound only at the end of intervals
    on which pointwise entropic chaos has already been established. -/
theorem budget_uniform_chaos (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      LocalBudget S φ T (-γ-ν₀)) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  obtain ⟨δ,hδ,hh⟩ := WindowMass.criterion hl hb hc one_pos
  exact hh.uniform_chaos hl hf hb hg hd hc fun T ht he =>
    (hh T ht).mpr ((budget_iff hl hb hc ht).mp (h T ht he))

theorem chaos_of_budget (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ T > (0:ℝ), LocalBudget S φ T (-γ-ν₀)) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  budget_uniform_chaos hl hf hb hg hd hc fun t ht _ => h t ht

def TranslationTest (u : ℝ → Velocity → ℝ) (T κ : ℝ) :=
  ∃ α ∈ Ioc (κ-2) 2, LocalIncrement u T κ α

theorem translation_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    TranslationTest u T (-γ-ν₀) ↔ Partial.LocallyBounded u T := by
  constructor
  · rintro ⟨α,ha,h⟩
    exact (increment_iff hl hb hc ht ha).mp h
  intro h
  have ha : (2:ℝ) ∈ Ioc (-γ-ν₀-2) 2 :=
    ⟨by linarith [(range S hb hc).2],le_rfl⟩
  exact ⟨2,ha,(increment_iff hl hb hc ht ha).mpr h⟩

theorem translation_global_iff (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ T > (0:ℝ), TranslationTest u T (-γ-ν₀)) ↔
    ∃ g, GlobalClassical b γ g ∧ Conclusions b γ f C A L g (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] g t := by
  obtain ⟨δ,hδ,h⟩ := WindowMass.criterion hl hb hc one_pos
  rw [← h.global_iff hl hf hb hg hd hc]
  exact ⟨fun hw t ht => (h t ht).mpr ((translation_iff hl hb hc ht).mp (hw t ht)),
    fun hw t ht => (translation_iff hl hb hc ht).mpr ((h t ht).mp (hw t ht))⟩

/-- It suffices to test the translation bound only at the end of intervals
    on which pointwise entropic chaos has already been established. -/
theorem translation_uniform_chaos (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      TranslationTest u T (-γ-ν₀)) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  obtain ⟨δ,hδ,hh⟩ := WindowMass.criterion hl hb hc one_pos
  exact hh.uniform_chaos hl hf hb hg hd hc fun T ht he =>
    (hh T ht).mpr ((translation_iff hl hb hc ht).mp (h T ht he))

theorem chaos_of_translation (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ T > (0:ℝ), TranslationTest u T (-γ-ν₀)) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  translation_uniform_chaos hl hf hb hg hd hc fun t ht _ => h t ht

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
