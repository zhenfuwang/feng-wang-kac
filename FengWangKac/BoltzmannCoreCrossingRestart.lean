import FengWangKac.BoltzmannCoreCrossingFisher
import FengWangKac.BoltzmannMassCrossingRestart

/-! # A uniform terminal bound from the interior lower estimate -/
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
namespace CoreCrossing
open MassCrossing
open KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized
variable {c₃ A₃ : ℝ}

theorem entry (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hc : 0 < c₀) (hU : 1 ≤ U)
    (hτ : 0 < τ) (w : Velocity) :
    ∃ n : ℕ, ∀ T ∈ Ioc (0:ℝ) 1, ∀ N₀ : ℝ, ∃ m : ℕ, ∀ N₁ : ℝ,
      ∀ V > (0:ℝ), ∃ d > (0:ℝ), ∃ Z > (0:ℝ),
      ∀ ⦃γ Λ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        LogSolution b γ u T c C a A L →
        (∀ t ∈ Icc 0 T, ∀ v, ‖v‖ ≤ 10 → c₀/4 ≤ u t v) →
        (∀ t ∈ Icc 0 T, CapMass.Growth (u t) 0 U 2) →
        moment (2*(n+6)) (u 0) ≤ N₀ →
        moment (2*(m+6)) (u 0) ≤ N₁ → SameMoments (u 0) (thermal τ w) →
        (∀ v, u T v ≤ V) → γ+ν₀ < -2 → -2-d ≤ γ+ν₀ →
        Damping.TerminalBound b γ (u T) Z := by
  obtain ⟨n,hn⟩ := creation h₀ hb hν hc hU 0
  refine ⟨n,fun T hT N₀ => ?_⟩
  obtain ⟨I,hI,hi⟩ := hn T hT N₀
  obtain ⟨j,hj⟩ := UniformCrossing.terminal hb hν hτ w hI
  obtain ⟨m,hm⟩ := creation h₀ hb hν hc hU j
  refine ⟨m,fun N₁ V hV => ?_⟩
  obtain ⟨J,hJ,hJ'⟩ := hm T hT N₁
  obtain ⟨d,hd,Z,hZ,h⟩ := hj J hJ J V hV
  refine ⟨d,hd,Z,hZ,?_⟩
  intro γ Λ c C a A L u hγ hg hs hu hl hw hN hN' he hr hcrit hδ
  obtain ⟨hi',h₂⟩ := hi hγ hg hs hu hl hw hN
  obtain ⟨hp,hq⟩ := hJ' hγ hg hs hu hl hw hN'
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have ht := right_mem_Icc.mpr hu.time
  have ha' := LongTime.moments hu hb.folded hsoft ht
  have hf := hu.slice _ ht
  exact h hf hsoft hcrit hδ hg hs ((UniformCrossing.information_le hf 0).trans hi') hp
    ((Uniform.moment_le hf (by decide : 0 < 2*(0+6)) (by decide : 2 ≤ 2*(0+6))).trans h₂) hq
    ⟨ha'.mass.trans he.mass,fun ξ => (ha'.momentum ξ).trans (he.momentum ξ),
      ha'.energy.trans he.energy⟩ hr

end CoreCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
