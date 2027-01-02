import FengWangKac.BoltzmannFreeDataCreate
import FengWangKac.BoltzmannUniformDataEntry

/-! # Entry into the global regime after a positive-time height bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling.UniformData
open ThermalTail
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
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}
variable {γ₂ γ₃ I₀ J₀ J₁ M₂ c₃ d₆ : ℝ} {j₁ m₃ i₀ i₁ : ℕ}
open Neighborhood (power_mono prices_common rate_uniform)
open Fisher.PowerWeight

theorem entry_late (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hτ : 0 < τ) (w : Velocity) :
    ∃ n : ℕ, ∀ T ∈ Ioc (0:ℝ) 1, ∀ U > (0:ℝ), ∀ B N₀ : ℝ, ∃ m : ℕ, ∀ N₁ : ℝ,
      ∃ d > (0:ℝ), ∃ Z > (0:ℝ),
      ∀ ⦃γ Λ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        LogSolution b γ u T c C a A L →
        moment (2*(n+6)) (u 0) ≤ N₀ → moment (2*(m+6)) (u 0) ≤ N₁ →
        (∀ t ∈ Icc 0 T, Expected volume (fun v => u t v^3) B) →
        (∀ t ∈ Icc (T/4) T, ∀ v, u t v ≤ U) → SameMoments (u 0) (thermal τ w) →
        γ+ν₀ < -2 → -2-d ≤ γ+ν₀ → Damping.TerminalBound b γ (u T) Z := by
  obtain ⟨n,hn⟩ := create_late h₀ hb hν 0
  refine ⟨n,fun T hT U hU B N₀ => ?_⟩
  obtain ⟨I,hI,hi⟩ := hn T hT U hU B N₀
  obtain ⟨j,hj⟩ := UniformCrossing.terminal hb hν hτ w hI
  obtain ⟨m,hm⟩ := create_late h₀ hb hν j
  refine ⟨m,fun N₁ => ?_⟩
  obtain ⟨J,hJ,hJ'⟩ := hm T hT U hU B N₁
  obtain ⟨d,hd,Z,hZ,h⟩ := hj J hJ J U hU
  refine ⟨d,hd,Z,hZ,?_⟩
  intro γ Λ c C a A L u hγ hg hs hu hN hN' h₃ hl he hcrit hδ
  obtain ⟨hi',h₂⟩ := hi hγ hg hs hu hN h₃ hl
  obtain ⟨hp,hq⟩ := hJ' hγ hg hs hu hN' h₃ hl
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have ht := right_mem_Icc.mpr hu.time
  have ha' := LongTime.moments hu hb.folded hsoft ht
  have hf := hu.slice _ ht
  exact h hf hsoft hcrit hδ hg hs ((UniformCrossing.information_le hf 0).trans hi') hp
    ((Uniform.moment_le hf (by decide : 0 < 2*(0+6)) (by decide : 2 ≤ 2*(0+6))).trans h₂) hq
    ⟨ha'.mass.trans he.mass,fun ξ => (ha'.momentum ξ).trans (he.momentum ξ),
      ha'.energy.trans he.energy⟩ (hl T ⟨by linarith [hT.1],le_rfl⟩)

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
