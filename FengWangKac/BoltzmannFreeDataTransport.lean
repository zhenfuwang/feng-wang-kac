import FengWangKac.BoltzmannUniformDataChaos
import FengWangKac.BoltzmannUniformCrossingChaos

/-! # Restart at a uniformly bounded positive-time slice using transported Fisher information -/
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

/-- The Gaussian constants in the individual log solutions are unrestricted. -/
theorem transport (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hτ : 0 < τ) (w : Velocity) (hI : 0 < I) :
    ∃ j : ℕ, ∀ J₀ > (0:ℝ), ∀ N U : ℝ, 0 < U → ∃ d > (0:ℝ), ∃ Z > (0:ℝ),
      ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        LogSolution b γ u T c C a A L → T ≤ 1 →
        Fisher.information (u 0) ≤ I → moment 2 (u 0) ≤ I → info j (u 0) ≤ J₀ →
        moment (2*(2*(j+1)+6)) (u 0) ≤ N → SameMoments (u 0) (thermal τ w) →
        (∀ v, u T v ≤ U) → γ+ν₀ < -2 → -2-d ≤ γ+ν₀ →
        Damping.TerminalBound b γ (u T) Z := by
  obtain ⟨j,hj⟩ := UniformCrossing.terminal hb hν hτ w hI
  refine ⟨j,fun J hJ N U hU => ?_⟩
  obtain ⟨B,hB,_,_,h₁⟩ := UniformCrossing.weighted_budget hb h₀ hν hJ one_pos j N
  obtain ⟨K,_,h₂⟩ := Uniform.moments_even hb h₀ j I N
  obtain ⟨d,hd,Z,hZ,h⟩ := hj B hB K U hU
  refine ⟨d,hd,Z,hZ,?_⟩
  intro γ Λ T c C a A L u hγ hg hs hu ht hi he hJ' hm hw hr hc hδ
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have ha := right_mem_Icc.mpr hu.time
  have hT := LongTime.moments hu hb.folded hsoft ha
  have hf := hu.slice _ ha
  have hi' := (Fisher.regular_antitone hu hb hsoft hg hs (left_mem_Icc.mpr hu.time) ha ha.1).trans hi
  have he' := (energy_conserved hf hu.initial hT).le.trans he
  exact h hf hsoft hc hδ hg hs hi' ((h₁ hγ hg hs hu ht hJ' hm).1 _ ha) he'
    (h₂ hγ hg hs hu hi (moment_below hu.initial hm (by omega)) _ ha)
    ⟨hT.mass.trans hw.mass,fun ξ => (hT.momentum ξ).trans (hw.momentum ξ),
      hT.energy.trans hw.energy⟩ hr

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
