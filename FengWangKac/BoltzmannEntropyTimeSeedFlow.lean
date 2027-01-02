import FengWangKac.BoltzmannEntropyTimeSeedInverse

/-! # The weak time derivative for bounded Lipschitz probes -/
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
namespace EntropySeed
open Relaxation EntropyCompact Comparison
open Appendix.ClassicalUpgrade Fluctuation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

variable {W₁ : Rate}

theorem cut_test (hw : W₁.pair.Bounded R) (hi : Integrable f)
    (hm : Measurable ψ) (hB : ∀ v, ‖ψ v‖ ≤ B) :
    (∫ v, ψ v * Boltzmann.Q W₁ f f v) = Comparison.flow W₁ f ψ := by
  let g := fun p : Pair => ψ p.1
  have hg : Measurable g := hm.comp measurable_fst
  have hG : ∀ p, ‖g p‖ ≤ B := fun _ => hB _
  have hh : Integrable (product f f) := hi.mul_prod hi
  have h := (hw.generator hh).bdd_mul hg.aestronglyMeasurable ⟨B,hG⟩
  refine Eq.trans ?_ ((hw.test hh hg.aestronglyMeasurable hG).trans ?_)
  · refine Eq.trans ?_ (integral_prod _ h).symm
    simp only [Boltzmann.Q,g,integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Jump.move,Rate.pair_target,g,Comparison.impact,before]

theorem quadratic (hp : Comparison.Probe ψ K) (hB : ∀ v, ‖ψ v‖ ≤ B) :
    QuadraticTest ψ B := by
  have hb := (norm_nonneg _).trans (hB 0)
  exact ⟨hp.meas,hb,fun v => (hB v).trans (le_mul_of_one_le_right hb (linearEnergy_one v))⟩

theorem flow_identity (hf : LogSlice f c C a A L) (hb : FirstMoment b) (hγ : VerySoft γ)
    (hp : Comparison.Probe ψ K) (hB : ∀ v, ‖ψ v‖ ≤ B) :
    (∫ v, ψ v * softQ b γ f v) = Comparison.flow (full b γ) f ψ := by
  have hi := hp.integrable (SharpCooling.density hf) hγ (inverse_of_slice hf le_rfl)
    (Fisher.Weighted.information_nonnegative _) hb
  have ht := flow_full hb.folded hf.continuous.measurable hp.meas hi
  have h₀ : Tendsto fraction atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_limit,Eventually.of_forall fun m => (fraction_range m).1⟩
  refine tendsto_nhds_unique (((quadratic hp hB).cut_limit hf hb.folded hγ).comp h₀) ?_
  exact ht.congr' (Eventually.of_forall fun i => (cut_test
    (approximate_bounded hb.folded hγ i) hf.density.integrable hp.meas hB).symm)

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
