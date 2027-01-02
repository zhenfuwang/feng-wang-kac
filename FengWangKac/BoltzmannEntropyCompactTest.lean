import FengWangKac.BoltzmannEntropyCompactCharge

/-! # The angular increment controls bounded tests of the normalized gain -/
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

theorem test_defect (hb : b.Cutoff) (hf : PositiveDensity f) (P : UnitTest) :
    |b.mass * ((∫ v, P.val v ∂gain b f) - ∫ v, P.val v ∂velocityLaw f)| ≤
      ∫ x, |(full b 0).pair.move (product f f) x| ∂(full b 0).pair.law := by
  let g := fun p : Pair => P.val p.1
  have hg : Measurable g := P.property.1.comp measurable_fst
  have hG (p : Pair) : ‖g p‖ ≤ 1 := P.property.2 _
  have hw := maxwell_frequency hb
  have h : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  have hi := (hw.generator h).bdd_mul hg.aestronglyMeasurable ⟨1,hG⟩
  have hj := hw.move h
  have ht := hj.bdd_mul ((full b 0).pair.source_meas hg.aestronglyMeasurable)
    ⟨1,fun x => hG x.1⟩
  have he : (∫ p, g p * (full b 0).pair.generator (product f f) p) =
      b.mass * ((∫ v, P.val v ∂gain b f) - ∫ v, P.val v ∂velocityLaw f) := by
    refine (integral_prod _ hi).trans ?_
    simp only [g,integral_const_mul]
    exact maxwell_weak hb hf P
  rw [← he,Jump.test_generator ht]
  refine abs_integral_le_integral_abs.trans (integral_mono ht.abs hj.abs (fun x => ?_))
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hG _)

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
