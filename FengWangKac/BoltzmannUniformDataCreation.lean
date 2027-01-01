import FengWangKac.BoltzmannUniformDataRestart

/-! # Polynomial Fisher bounds at the common existence time -/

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

theorem creation (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hc : 0 < c₀) (ha : 0 < A₀) (hP : 3 < P) (j₀ : ℕ) :
    ∃ n : ℕ, ∀ X ≥ (1:ℝ), ∀ T ∈ Ioc (0:ℝ) 1, ∀ N₀ : ℝ, ∃ I > (0:ℝ),
      ∀ ⦃γ Λ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        LogSolution b γ u T c C a A L →
        (∀ v, bell c₀ A₀ v ≤ u 0 v) → moment (2*(n+6)) (u 0) ≤ N₀ →
        (∀ t ∈ Icc 0 T, Decay (u t) P X) →
        Fisher.PowerWeight.info j₀ (u T) ≤ I ∧ moment (2*(j₀+6)) (u T) ≤ I := by
  obtain ⟨n,hn⟩ := FisherCreation.initial h₀ hb hν j₀
  refine ⟨n,fun X hX T hT N₀ => ?_⟩
  obtain ⟨I,hI,hi⟩ := hn c₀ A₀ (|cube P X|+1) hc ha (by positivity) N₀ T hT.1
  refine ⟨I,hI,?_⟩
  intro γ Λ c C a A L u hγ hg hd hu hl hm hw
  exact hi hγ hg hd hu ⟨le_rfl,hT.2⟩ hl hm (fun t ht =>
    (cubic (density (hu.slice _ ht)) hP (hw _ ht) (one_pos.trans_le hX)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

theorem basic (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hc : 0 < c₀) (ha : 0 < A₀) (hP : 3 < P) :
    ∃ n : ℕ, ∀ X ≥ (1:ℝ), ∀ T ∈ Ioc (0:ℝ) 1, ∀ N₀ : ℝ, ∃ I > (0:ℝ),
      ∀ ⦃γ Λ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        LogSolution b γ u T c C a A L →
        (∀ v, bell c₀ A₀ v ≤ u 0 v) → moment (2*(n+6)) (u 0) ≤ N₀ →
        (∀ t ∈ Icc 0 T, Decay (u t) P X) →
        Fisher.information (u T) ≤ I ∧ moment 2 (u T) ≤ I := by
  obtain ⟨n,hn⟩ := creation h₀ hb hν hc ha hP 0
  refine ⟨n,fun X hX T hT N₀ => ?_⟩
  obtain ⟨I,hI,hi⟩ := hn X hX T hT N₀
  refine ⟨I,hI,?_⟩
  intro γ Λ c C a A L u hγ hg hd hu hl hm hw
  obtain ⟨hv,hp⟩ := hi hγ hg hd hu hl hm hw
  have hf := hu.slice _ (right_mem_Icc.mpr hu.time)
  exact ⟨(UniformCrossing.information_le hf 0).trans hv,
    (Uniform.moment_le hf (by decide : 0 < 2*(0+6)) (by decide : 2 ≤ 2*(0+6))).trans hp⟩

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
