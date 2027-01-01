import FengWangKac.BoltzmannSharpTransferEstimate
import FengWangKac.BoltzmannCompactChaosZone

/-! # Improved low-speed error for the limiting density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace SharpTransfer
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}

def coefficient (f : Velocity → ℝ) :=
  constant (Fisher.information f) (Fisher.cubicCap f) one_cubic.choose

theorem coefficient_nn (H : S.Limit φ u) : 0 ≤ coefficient f :=
  constant_nn (referenceFI_nn H) (CompactChaos.cap_nonneg S) one_cubic.choose_spec.1

theorem truncated_transfer (hr : FarTurns b γ (u t) ρ B) (H : S.Limit φ u)
    (ht : 0 ≤ t) (hρ : 0 < ρ) (m : ℕ) :
    TransferBound (approximate b γ m) (u t) (2*B) (discardedCost b γ ρ * (ρ*coefficient f)) := by
  intro h I ψ hh hI hj ha
  have hf := H.density t ht
  have hK := referenceFI_nn H
  have hp (n : ℕ) : velocityL1 (u t) (S.path (φ n) t) =
      velocityL1 (S.path (φ n) t) (u t) :=
    integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)
  have hl (n : ℕ) :
      transfer (approximate b γ m) (u t) h ψ ≤
        (B+smoothingCost b γ ρ m*velocityL1 (S.path (φ n) t) (u t))*velocityL1 (u t) h +
          discardedCost b γ ρ * (ρ*coefficient f) * (1+I^2) := by
    obtain ⟨_,_,_,_,_,hg⟩ := S.slice (φ n) ht
    rw [← hp n]
    exact transfer_estimate hg (S.information _ ht) (S.cubic _ ht) hf (H.cubic ht) hK
      (CompactChaos.cap_nonneg S) hρ hh (one_cubic.choose_spec.2 h I hh hI hj)
      (discardedCost_nn S.base hρ _) fun w => row_le hr hg hf ha S.base S.soft hρ w m
  have he := ((((H.strong _ ht).const_mul (smoothingCost b γ ρ m)).const_add B).mul_const
    (velocityL1 (u t) h)).add_const (discardedCost b γ ρ * (ρ*coefficient f) * (1+I^2))
  rw [mul_zero,add_zero] at he
  exact (ge_of_tendsto' he hl).trans_eq (by rw [distance_positiveMass hf hh]; ring)

theorem at_time (hr : FarTurns b γ (u t) ρ B) (H : S.Limit φ u)
    (ht : 0 ≤ t) (hρ : 0 < ρ) :
    TransferAt b γ (u t) (2*B) (discardedCost b γ ρ * (ρ*coefficient f)) := by
  intro ε he
  exact Frequently.of_forall fun m => (truncated_transfer hr H ht hρ m).mono (H.density _ ht)
    (le_add_of_nonneg_right he.le) (le_add_of_nonneg_right he.le)

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
