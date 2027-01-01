import FengWangKac.BoltzmannMassLeftGain
import FengWangKac.BoltzmannWindowMassGlobal

/-! # Left and right concentration tests at every positive time -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace Left
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem at_time (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    Test u (-γ-2) T ↔ LocallyBounded u T := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  refine ⟨?_,Left.regular hl ht ⟨P₂.pos,P₂.sub⟩⟩
  rintro ⟨b₁,hh,s,hs,h⟩
  exact local_of_average hl hb hc hs.1 hs.2 hh.2 h

theorem left_right (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    Test u (-γ-2) T ↔ MassTime.Test u (-γ-2) T := by
  rw [at_time hl hb hc ht,Superlevel.mass_at hl hb hc ht,Superlevel.regular_def ht]

theorem global_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ T > 0, Test u (-γ-2) T) ↔
    ∃ g, GlobalClassical b γ g ∧ Conclusions b γ f C a L g (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] g t := by
  rw [← MassTime.test_iff hl hf hb hg hd hc]
  exact ⟨fun hw t ht => (left_right hl hb hc ht).mp (hw t ht),
    fun hw t ht => (left_right hl hb hc ht).mpr (hw t ht)⟩

theorem uniform_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ T > (0:ℝ), (∀ t ∈ Icc 0 T, CompactChaos.Point (particles hf.slice hb.folded S.soft) u t) →
      Test u (-γ-2) T) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  obtain ⟨δ,hδ,hh⟩ := WindowMass.criterion hl hb hc one_pos
  exact hh.uniform_chaos hl hf hb hg hd hc fun T ht hs =>
    (hh T ht).mpr ((at_time hl hb hc ht).mp (h T ht hs))

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
