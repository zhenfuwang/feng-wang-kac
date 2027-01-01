import FengWangKac.BoltzmannUniformDataLifespan
import FengWangKac.BoltzmannUniformCrossingChaos
import FengWangKac.BoltzmannFisherCreationInitial

/-! # Use an integral bound on a positive-time slice to continue the original particle problem -/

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

theorem restart (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : LogSolution b γ u T c C₁ a₁ A L₁) (hi : u 0 = f)
    (hz : Damping.TerminalBound b γ (u T) M) :
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded hγ) ∧
      EqOn q u (Icc 0 T) ∧ ∀ t ≥ T, ∀ v, q t v ≤ M := by
  have htail {s c C a A L} {q : ℝ → Velocity → ℝ} (hs : T ≤ s)
      (hq : LogSolution b γ q s c C a A L) (he : q 0 = f) : ∀ v, q s v ≤ M := by
    have ht : T ∈ Icc (0:ℝ) s := ⟨hu.time,hs⟩
    have h₀ : translateTime q T 0 = u T := by
      rw [translateTime,add_zero]
      exact regular_unique (restrict_solution hq ht) hu hb.folded hγ
        (he.trans hi.symm) (right_mem_Icc.mpr hu.time)
    simpa only [translateTime,add_sub_cancel] using hz (shifted_log hq ht) h₀
  have hm : Damping.TerminalBound b γ f (max C₁ M) := by
    intro s c' C' a' A' L' q hq he v
    rcases le_total T s with hs|hs
    · exact (htail hs hq he v).trans (le_max_right _ _)
    have ht : s ∈ Icc (0:ℝ) T := ⟨hq.time,hs⟩
    rw [regular_unique hq (restrict_solution hu ht) hb.folded hγ
      (he.trans hi.symm) (right_mem_Icc.mpr hq.time)]
    exact ((hu.slice s ht).bounds.upper_const v).trans (le_max_left _ _)
  obtain ⟨q,hq,hr,_⟩ := hm.global hf hb hγ hg hd
  refine ⟨q,hq,hr,?_,?_⟩
  · obtain ⟨_,_,_,_,he⟩ := hr.solution T hu.time
    exact fun _ ht => regular_unique he hu hb.folded hγ (hr.initial.trans hi.symm) ht
  intro t ht
  obtain ⟨_,_,_,_,he⟩ := hr.solution t (hu.time.trans ht)
  exact htail ht he hr.initial

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
