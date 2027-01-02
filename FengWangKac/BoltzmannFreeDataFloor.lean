import FengWangKac.BoltzmannEntropyTimeSeedGaussian
import FengWangKac.BoltzmannUniformDataCreation

/-! # A Gaussian lower bound on the final half of a smoothing interval -/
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

theorem floor_late (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hT : 0 < T) (hM : 0 < M) {J : ℝ} (hJ : 0 < J) :
    ∃ c₀ > (0:ℝ), ∃ A₀ > (0:ℝ),
      ∀ ⦃γ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        VerySoft γ → LogSolution b γ u T c C a A L →
        (∀ t ∈ Icc (T/4) T, ∀ v, u t v ≤ M) → (∀ t ∈ Icc 0 T, moment 4 (u t) ≤ J) →
        ∀ t ∈ Icc (T/2) T, ∀ v, bell c₀ A₀ v ≤ u t v := by
  obtain ⟨c₀,hc,A₀,ha,h⟩ := SpatialFloor.EntropySeed.gaussian hb hν hJ hM
    (by positivity : 0 < T/4)
  refine ⟨c₀,hc,A₀,ha,?_⟩
  intro γ c C a A L u hγ hu hh hj t ht v
  have hs : T/4 ∈ Icc (0:ℝ) T := ⟨by positivity,by linarith⟩
  have h₁ := h (shifted_log hu hs) hγ (fun _ h => hh _ (add_time h))
    (fun _ h => hj _ (Icc_subset_Icc hs.1 le_rfl (add_time h)))
    (t-T/4) ⟨by linarith [ht.1],sub_le_sub ht.2 le_rfl⟩ v
  simpa only [translateTime,add_sub_cancel] using h₁

theorem uniform_moment (h₀ : VerySoft γ₀) (n : ℕ) (B N : ℝ) :
    ∃ J > (0:ℝ), ∀ ⦃b : Angular⦄ ⦃γ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      b.Folded → γ ∈ Icc γ₀ (-2) → LogSolution b γ u T c C a A L →
      moment (2*(n+6)) (u 0) ≤ N →
      (∀ t ∈ Icc 0 T, Expected volume (fun v => u t v^3) B) →
      ∀ t ∈ Icc 0 T, ∀ k : ℕ, k ≤ 2*(n+6) → moment k (u t) ≤ J := by
  obtain ⟨K,hK,hk⟩ := Uniform.from_cubic h₀ n B N
  refine ⟨|N|+K,by positivity,?_⟩
  intro b γ T c C a A L u hb hγ hu hn h₃ t ht k hl
  have h₂ := (Uniform.moment_le hu.initial (by omega : 0 < 2*(n+6))
    (by omega : 2 ≤ 2*(n+6))).trans hn
  exact (Uniform.moment_le (hu.slice t ht) (by omega : 0 < 2*(n+6)) hl).trans
    ((hk hb hγ hu h₂ h₃ t ht).trans (add_le_add (hn.trans (le_abs_self _)) le_rfl))

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
