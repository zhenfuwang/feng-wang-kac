import FengWangKac.BoltzmannEntropyCompactCharge
import FengWangKac.BoltzmannLongDissipation

/-! # Discarding the soft speed factor at the cost of the third moment -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem weighted_defect (hb : b.Folded) (hc : b'.Cutoff)
    (hle : ∀ c, b' c ≤ b c) (hγ : VerySoft γ) (hf : LogSlice f c C a A L)
    (hJ : moment 3 f ≤ J) (hd : 0 < δ) :
    (∫ x, |(full b' 0).pair.move (product f f) x| ∂(full b' 0).pair.law) ≤
      δ * (b'.mass * (36*J)) + δ⁻¹ * (4*dissipationRate b γ f) := by
  have h := EntropyCompact.cost_mean hc hf hJ
  have hr : Integrable (fun x => cost b' f (reversal x)) events :=
    reversal_preserving.integrable_comp_of_integrable h.integrable
  have he : (∫ x, cost b' f (reversal x) ∂events) = ∫ x, cost b' f x ∂events :=
    reversal_preserving.integral_comp' _
  obtain ⟨hp,hp'⟩ := paid_integral (full_dissipation hf hb hγ).1
  have hi := (maxwell_frequency hc).move (f := product f f)
    (hf.density.integrable.mul_prod hf.density.integrable)
  have hj := (full b' 0).pair.law_integrable.mp hi.abs
  have ha : Integrable (fun x => cost b' f x + cost b' f (reversal x)) events :=
    h.integrable.add hr
  rw [(full b' 0).pair.law_integral]
  refine (integral_mono hj ((ha.const_mul δ).add (hp.const_mul δ⁻¹))
    (fun x => ?_)).trans ?_
  · have hw := cost_bound hf.density hγ hle hd x
    rw [discrepancy,Relaxation.mass,Relaxation.mass,before_reverse] at hw
    simp only [Jump.move,Rate.pair_target,Pi.add_apply]
    exact hw
  change (∫ x, δ*(cost b' f x + cost b' f (reversal x)) + δ⁻¹ * paid b γ f x ∂events) ≤ _
  rw [integral_add (ha.const_mul _) (hp.const_mul _),integral_const_mul,integral_const_mul,
    integral_add h.integrable hr,he,hp']
  gcongr
  linarith only [h.le]

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
