import FengWangKac.BoltzmannAccumulatedRegular

/-! # A summability dichotomy and the obstruction to uniform entropic chaos -/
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
open MassTime (radius_pos radius_one twice)

local notation "dy" => MassTime.radius

def Detects (u : ℝ → Velocity → ℝ) (γ j ν₀ H δ : ℝ) : Prop :=
  ∀ T > (0:ℝ), Sparse u γ j ν₀ T H δ ↔ LocallyBounded u T

/-- One threshold at all terminal times. At a regular time even the unaveraged
series converges. At any other positive time all sufficiently large partial
sums grow at least linearly. -/
theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hH : 0 < H) :
    ∃ δ > (0:ℝ), Detects u γ (3/ν₀) ν₀ H δ := by
  obtain ⟨δ,hδ,h⟩ := shorter hl hb hc hH
  have hn := hb.exponent.1
  exact ⟨δ,hδ,fun T ht => ⟨h T ht,fun hr => sparse_of_summable hl
    (by positivity) ht.le hH hδ (summable hl (by positivity) ht hH hn hr)⟩⟩

theorem summable_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hH : 0 < H) (ht : 0 < T) :
    Summable (cost u γ (3/ν₀) ν₀ T H) ↔ LocallyBounded u T := by
  obtain ⟨δ,hδ,h⟩ := criterion hl hb hc hH
  have hn := hb.exponent.1
  exact ⟨fun hs => (h T ht).mp (sparse_of_summable hl (by positivity) ht.le hH hδ hs),
    summable hl (by positivity) ht hH hn⟩

theorem Detects.global_iff (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hh : Detects u γ (3/ν₀) ν₀ H δ) :
    (∀ T > (0:ℝ), Sparse u γ (3/ν₀) ν₀ T H δ) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C A L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  rw [← LeftPeak.global_iff hl hf hb hg hd hc]
  constructor
  · intro h t ht
    exact LeftPeak.regular ((hh t ht).mp (h t ht)) _
  intro h t ht
  exact (hh t ht).mpr (not_not.mp ((LeftPeak.type_iff hl hb hc ht).not.mp (h t ht)))

theorem Detects.uniform_chaos (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hh : Detects u γ (3/ν₀) ν₀ H δ)
    (h : ∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      Sparse u γ (3/ν₀) ν₀ T H δ) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  LeftPeak.uniform_chaos hl hf hb hg hd hc (fun t ht he =>
    LeftPeak.regular ((hh t ht).mp (h t ht he)) _)

theorem failure (hl : S.Limit φ u) (hf : Datum f C A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded S.soft) u) :
    ∃ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) ∧
      ∀ H > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
        δ*n < total u γ (3/ν₀) ν₀ T H n := by
  obtain ⟨T,hT,hs,_,hp,_⟩ := LeftPeak.loss_of_chaos hl hf hb hg hd hc hn
  refine ⟨T,hT,hp,fun H hH => ?_⟩
  obtain ⟨δ,hδ,hh⟩ := criterion hl hb hc hH
  have hz := (hh T hT).not.mpr ((LeftPeak.type_iff hl hb hc hT).mp hs)
  rw [Sparse,not_frequently] at hz
  exact ⟨δ,hδ,hz.mono fun _ hi => lt_of_not_ge hi⟩

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
