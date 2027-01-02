import FengWangKac.BoltzmannDiffuseSupply
import FengWangKac.BoltzmannDiffusePropagation
import FengWangKac.BoltzmannMassCrossingClosure
import FengWangKac.BoltzmannMassCrossingTuning

/-! # Local estimates with an entropy budget and no initial floor -/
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
namespace Diffuse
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
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
open Appendix.Regularized
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open MassCrossing

structure Data (f : Velocity → ℝ) (U H J a ε₀ κ : ℝ) (n₁ : ℕ) : Prop where
  entropy : boltzmannEntropy f ≤ H
  energy : (∫ v, ‖v‖^2*f v) ≤ J
  large : CapMass.Growth f 0 (U-1) κ
  small : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁

theorem supply (hM : 1 ≤ M) (hc : 0 < c₀) (hδ : 0 < δ) (ρ : ℝ) :
    Supplies (fun f => Patch f M c₀ δ ρ) (δ*min c₀ 1) (M+1) := by
  intro f g hg heq h
  exact (h.transfer hg.measurable heq).reserve hg hM hc hδ

theorem local_bounds (h : Plan (fun f => Patch f M₃ c₀ δ ρ)
    b γ₀ γ ν₀ κ U m R M a ε₀ V T₀ n₁)
    (hp : ∀ ⦃f : Velocity → ℝ⦄, PositiveDensity f → Measurable f →
      Expected volume (expense f) (total H J) → Patch f M₃ c₀ δ ρ)
    (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a₁ A L)
    (he : q₁ 0 = f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hi : Data f U H J a ε₀ κ n₁) (ht : T ≤ T₀)
    (hm : MomentControl b γ (2*U) N M n₁)
    (hN : Relaxation.moment (2*(n₁+6)) f ≤ N) :
    (∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (q₁ s) 0 U κ ∧
      Relaxation.moment (2*(n₁+6)) (q₁ s) ≤ M) ∧
    ∀ s ∈ Ioc (0:ℝ) T, ∀ v, q₁ s v ≤ SharpCooling.upper ν₀ κ V s := by
  refine h.local_from hl hu he hb hi.large hi.small ?_ ht hm hN
  intro t ht' _ s hs
  have hs' := Icc_subset_Icc_right ht'.2 hs
  have hw := stopped hu hb.folded S.soft hs' (H := H) (J := J)
    (by rw [he]; exact hi.entropy) (by rw [he]; exact hi.energy)
  have hq := hu.slice s hs'
  exact (hp hq.density hq.continuous.measurable hw).transfer
    (hl.density s hs.1).measurable (hl.agreement hu he hs').symm

end Diffuse
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
